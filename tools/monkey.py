"""猴子測試：對 Clawd、小屋、右鍵選單亂點亂拖，找固定順序的 --selftest 抓不到的奇怪組合（只支援 Windows）。

用法：
    python -X utf8 tools\\monkey.py                          亂玩約一分鐘，種子隨機（會印出來）
    python -X utf8 tools\\monkey.py --seed 7 --seconds 300   指定種子、玩久一點
    python -X utf8 tools\\monkey.py --only house             只玩小屋（pet 本體／house 小屋／menu 右鍵選單／all 全部）
    python -X utf8 tools\\monkey.py --seed 7 --clock fake --steps 812    重跑某一回合到第 812 步（失敗時會印出這行）

結束碼：0＝沒事，1＝找到問題（印出種子、第幾步、最後幾十個動作、當時的狀態、重跑指令），2＝測試開不起來。
環境變數 CLAWD_TK_IMAGE=1：測 Tk 圖片那條退路。--src 資料夾：改測另一份 src（例如故意弄壞的暫存副本）。

怎麼玩：一回合開一隻新的 Clawd（設定、螢幕排列、DPI 都隨機），兩隻「猴子」同時動作，所以會疊出「拎著時切模式又開小屋」這種組合：
    滑鼠猴：點、連點、摸、拎、甩、丟、按著不放就去做別的、右鍵、小屋每個按鈕、選單的滑鼠和鍵盤
    世界猴：F9、叫回來、全螢幕、視窗平台、換螢幕、Claude Code 事件、電池、出錯、改設定、開關小屋、發呆很久、電腦睡著又醒來
回合輪流用兩種時鐘：
    fake  假時鐘，after() 也照假時間排，一分鐘可以玩掉好幾個小時；同一個種子每次結果都一樣
    real  真的 App.mainloop()，測 FrameTimer 和 after() 之間的切換。時間是真的，所以重跑不保證每一格都相同

不會打擾你：整個測試在另一個看不見的 Windows 桌面上跑，碰不到你的視窗、焦點、滑鼠鍵盤，也碰不到正在跑的 Clawd。
游標、按鍵、螢幕、別的視窗、剪貼簿、開機啟動、捷徑都是假的；設定、記錄、狀態檔寫在暫存資料夾，寫到別的地方會當場擋下並算失敗。
"""
import argparse, collections, ctypes, faulthandler, gc, hashlib, heapq, json, math, os, random, re, shutil, sys, tempfile, threading, time, traceback

sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)

FAKE_STEPS = 900            # 假時鐘的一回合玩幾步
REAL_SECS = 12.0            # 真時鐘的一回合玩幾秒
SETTLE_EVERY = 120          # 假時鐘：每幾步收拾乾淨、量一次資源（GDI、記憶體…）
PIXELS_EVERY = 25           # 每幾步抓一次視窗真正顯示的內容來比對（要等桌面更新，比較慢）
HANG = 20.0                 # 真實時間幾秒沒有動靜＝卡死
SHOW_LAST = 60              # 失敗時印最後幾筆動作
GROWTH = {'GDI': 15, 'USER': 8, '記憶體 MB': 8, 'Tk 圖片': 8, 'Tcl 指令': 30, 'after 工作': 4}   # 資源可以多出多少（字型、快取暖機會多一點，量過長時間會停在固定的數字）

# 已知、還沒修的蟲：(正規表示式, 說明)。對到的只計數、不算失敗，讓測試繼續往下跑；修好就刪掉那一行
KNOWN = []

# 螢幕排列：每個螢幕的工作區（左, 上, 右, 下），下面另外有 48 px 工作列
LAYOUTS = ([(0, 0, 1920, 1032)], [(0, 0, 1366, 720)],
           [(0, 0, 1920, 1032), (1920, 0, 3840, 1032)],          # 一樣高
           [(-1920, 200, 0, 1232), (0, 0, 1920, 1032)],          # 左邊的比較低
           [(0, 0, 1920, 1032), (1920, -300, 3200, 700)],        # 右邊的比較高
           [(0, 0, 2560, 1392), (300, -1080, 2220, -48)])        # 上下疊
CC_STATES = ('ask', 'type', 'search', 'listen', 'idle')
SWITCHES = ('perch', 'perch_flee', 'zerog', 'rainbow', 'roam', 'fullscreen_hide')


# ───────────────────────── 隔離 ─────────────────────────
def hidden_desktop():
    """主執行緒換到一個看不見的桌面：之後開的視窗你都看不到，也搶不到焦點、收不到真的滑鼠。要在第一個視窗之前叫"""
    u = ctypes.WinDLL('user32', use_last_error=True)
    u.CreateDesktopW.restype = ctypes.c_void_p; u.SetThreadDesktop.argtypes = [ctypes.c_void_p]
    h = u.CreateDesktopW('ClawdMonkey%d' % os.getpid(), None, None, 0, 0x10000000, None)      # GENERIC_ALL；程序結束時系統會收掉
    return bool(h and u.SetThreadDesktop(h))


def guard(tmp, tell):
    """Python 的稽核鉤子：寫暫存資料夾以外的檔案、改登錄檔、開別的程式，一律擋下並回報"""
    tmp = os.path.normcase(os.path.realpath(tmp)); W = os.O_WRONLY | os.O_RDWR | os.O_CREAT | os.O_APPEND | os.O_TRUNC
    def ok(p):
        if isinstance(p, int): return True
        p = os.path.normcase(os.path.realpath(os.fsdecode(p)))
        return p.startswith(tmp) or p.endswith('nul')
    def hook(ev, args):
        bad = None
        if ev == 'open':
            mode, flags = args[1], args[2]
            if (mode and set(mode) & set('wax+')) or (not mode and isinstance(flags, int) and flags & W): bad = not ok(args[0])
        elif ev in ('os.remove', 'os.rename', 'os.rmdir', 'os.truncate'): bad = not ok(args[0])
        elif ev in ('winreg.SetValue', 'winreg.DeleteValue', 'winreg.DeleteKey', 'winreg.CreateKey', 'os.startfile', 'subprocess.Popen', 'os.system', 'webbrowser.open'): bad = True
        if bad:
            tell('想動到測試以外的東西：%s %r' % (ev, args[:2])); raise PermissionError('monkey: ' + ev)
    sys.addaudithook(hook)


def user_files():
    """使用者的設定、記錄、開機啟動、捷徑現在的樣子（跑前跑後比對用）"""
    import platform_win as W
    root = os.path.dirname(HERE); out = {}
    for d in ('', 'src', 'Clawd'):
        for f in ('settings.json', 'error.log'):
            p = os.path.join(root, d, f)
            try:
                with open(p, 'rb') as fh: out[os.path.join(d, f)] = hashlib.sha1(fh.read()).hexdigest()
            except OSError: out[os.path.join(d, f)] = None
    out['開機啟動'] = (W._reg_get(W.RUN_KEY, W.STARTUP_NAME), W._reg_get(W.APPROVED_KEY, W.STARTUP_NAME))
    try: out['桌面捷徑'] = os.stat(W.shortcut_path()).st_mtime_ns
    except OSError: out['桌面捷徑'] = None
    return out


class FakeTime:
    """假時鐘：頂替各模組裡的 time。每問一次往前 2 微秒（真的時間也不會停住）"""
    def __init__(self, wall): self.now, self.wall = 1000.0, wall
    def perf_counter(self): self.now += 2e-6; return self.now
    def time(self): return self.wall + self.now
    def __getattr__(self, name): return getattr(time, name)


class World:
    """假的外界：螢幕、游標、按鍵、別的視窗、全螢幕、電池、系統設定。頂替平台層的函式（install）"""
    def __init__(self, rng, tmp, clk, real):
        self.rng, self.clk, self.real = rng, clk, real
        self.mons = rng.choice(LAYOUTS); self.dpi = rng.choice((96, 96, 120, 144, 192))
        self.cur = (600, 400); self.keys, self.btn = set(), set(); self.li = 1
        self.wins = []; self.next_h = 0x7F000001              # 假視窗，前面的在上層：{'h', 'r', 'ok', 'zoom'}
        self.fs = False; self.battery = rng.choice((None, False, True))
        self.fg = True                                        # 右鍵選單還在前景嗎
        self.auto = self.link = False; self.exe = rng.random() < 0.6; self.hk_ok = rng.random() < 0.8
        self.cc = os.path.join(tmp, 'cc_%d.json' % rng.randrange(10 ** 9))

    def mon(self, x, y): return min(self.mons, key=lambda m: math.hypot(max(m[0] - x, 0, x - m[2]), max(m[1] - y, 0, y - m[3] - 48)))
    def clamp(self, x, y):
        m = self.mon(x, y); return round(min(m[2] - 1, max(m[0], x))), round(min(m[3] + 47, max(m[1], y)))
    def reachable(self, rc):
        """視窗的標題列還有一段在螢幕裡：滑鼠拖不到比這更外面"""
        return any(min(rc[2], m[2]) - max(rc[0], m[0]) >= 60 and m[1] - 20 <= rc[1] <= m[3] for m in self.mons)
    def win(self, h): return next((w for w in self.wins if w['h'] == h), None)

    def platforms(self, min_w, headroom):
        """跑真的 platform_win.window_platforms，只有它問 Windows 的那幾個函式換成假的"""
        PW = self.PW; keep = PW.user32, PW.dwmapi; PW.user32, PW.dwmapi = self, None
        try: return self.real_platforms(min_w, headroom)
        finally: PW.user32, PW.dwmapi = keep
    def EnumWindows(self, cb, _): [cb(w['h'], 0) for w in self.wins]
    def IsWindowVisible(self, h): return self.win(h)['ok']
    def IsIconic(self, h): return False
    def IsZoomed(self, h): return self.win(h)['zoom']
    def GetWindowTextLengthW(self, h): return 1
    def GetWindowThreadProcessId(self, h, pid): return 0
    def GetWindowLongPtrW(self, h, i): return 0
    def GetClassNameW(self, h, buf, n): return 0

    def install(self, mods, PW):
        self.PW = PW; w = self
        def ok(h): v = w.win(h); return bool(v and v['ok'] and not v['zoom'])
        def rect(h): v = w.win(h); return v and v['r']
        class Hotkey:                                         # 假的 F9 執行緒：不註冊，正在跑的那隻 Clawd 才不會少了 F9
            def __init__(s, vk): s.vk, s.ok, s.pressed, s.on, s.on_hit, s.ready = vk, w.hk_ok, False, True, None, threading.Event()
            def start(s): s.ready.set()
            def stop(s): pass
            def enable(s, on): s.on = on
        def shortcut(cmd, folder=None):
            if w.real: time.sleep(0.3)
            w.link = w.rng.random() < 0.7; return w.link
        def auto_set(on, cmd): w.auto = bool(on); return True
        def never(*a, **k): raise AssertionError('猴子測試不能真的按鍵')
        fake = dict(cursor=lambda: w.cur, key_down=lambda vk: vk in w.keys or vk in w.btn, buttons_down=lambda: bool(w.btn),
                    last_input_tick=lambda: w.li, work_area=lambda x, y: w.mon(x, y), monitor_areas=lambda: sorted(w.mons),
                    monitor_at=lambda x, y: (w.mon(x, y), w.dpi), primary_dpi=lambda: w.dpi, system_dpi=lambda: w.dpi,
                    fullscreen_app=lambda own=None: w.fs, window_platforms=w.platforms, win_rect=rect, window_ok=ok,
                    is_foreground=lambda h: w.fg, system_lang=lambda: 'zh-TW', on_battery=lambda: w.battery, HotkeyThread=Hotkey,
                    open_path=lambda p: None, copy_text=lambda s, owner=None: w.rng.random() < 0.8, simulate_key=never, simulate_combo=never,
                    launch_cmd=lambda script=None: ['Clawd.exe'] if w.exe else None, single_instance=lambda: True,
                    autostart_enabled=lambda: w.auto, autostart_set=auto_set, autostart_sync=lambda cmd: False,
                    shortcut_exists=lambda folder=None: w.link, shortcut_create=shortcut)
        for name, fn in fake.items():
            for mod in mods:
                if hasattr(mod, name): setattr(mod, name, fn)


class Later:
    """假時鐘用的 threading.Thread：背景工作（建捷徑）改成 1.5 秒後在主執行緒做"""
    def __init__(self, s): self.s = s
    def Thread(self, target, daemon=None): self.target = target; return self
    def start(self): self.s.vafter(self.s.app.root, 1500, self.target)


# ───────────────────────── 一回合 ─────────────────────────
class Round:
    def __init__(self, lib, seed, only, real, steps, deadline, tmp):
        self.lib, self.seed, self.only, self.real, self.max_steps, self.deadline = lib, seed, only, real, steps, deadline
        self.m, self.H, self.px, self.P, self.PW, self.tk = lib.m, lib.H, lib.px, lib.P, lib.PW, lib.tk
        self.rng = random.Random(seed); random.seed(seed)     # 猴子用自己的亂數；Clawd 用全域的那個
        self.clk = time if real else FakeTime(time.time())
        self.w = World(self.rng, tmp, self.clk, real); self.w.real_platforms = lib.platforms; self.tmp = tmp
        self.log = collections.deque(maxlen=SHOW_LAST); self.trace = hashlib.sha1()
        self.failed = None; self.known = {}; self.step = 0; self.done = False
        self.vq, self.seq, self.dead = [], 0, set()           # 假時鐘的 after() 佇列
        self.since = {}; self.last_t = None; self.quiet = 0   # 各種狀態持續多久、發呆到什麼時候
        self.grab = self.over = None                          # 滑鼠按住時事件都給誰、游標上一次在誰身上
        self.switches = 0; self.samples = []; self.pix_step = 0; self.settling = False
        self.t0 = self.now(); self.beat = time.perf_counter(); self.app = None

    def now(self): return self.clk.perf_counter()
    def note(self, s, *a):
        s = '#%d %8.2fs %s' % (self.step, self.now() - self.t0, s % a if a else s); self.log.append(s); self.trace.update(s.encode())

    def fail(self, msg):
        for pat, why in KNOWN:
            if re.search(pat, msg): self.known.setdefault(why, set()).add(self.step); return
        if not self.failed: self.failed = msg; self.snap = self.state()
        self.done = True

    def state(self):
        a = self.app; w = self.w; out = {}
        if not a: return out
        for k in ('mode', 'size', 'S', 'fx', 'fy', 'vx', 'vy', 'geom', 'beh', 'air', 'held', 'press', 'hidden', 'burrow', 'carry', 'on', 'launch', 'launch_at', 'sleeping',
                  'zerog_until', 'spin_a', 'react_kind', 'react_until', 'dnd_until', 'cc_state', 'cc_agents', 'tw_shown', 'fs_snooze', 'recall_wave', 'fast', 'by_after', 'lw', 'errors'):
            v = getattr(a, k, '（沒有）'); out[k] = round(v, 2) if isinstance(v, float) else v
        out.update(現在=round(self.now(), 2), 塔=len(a.tower), 選單=bool(a.menu), 小屋=bool(a.house and a.house.is_open()), 泡泡=bool(a.bubble), 首次詢問=bool(a.setup),
                   游標=w.cur, 滑鼠鍵=sorted(w.btn), 全螢幕=w.fs, 螢幕=w.mons, 視窗=[(v['h'] & 0xFFFF, v['r'], v['ok'], v['zoom']) for v in w.wins], 語言=self.lib.i18n.current())
        return out

    # ── 開始、結束 ──
    def start(self):
        m, w, lib = self.m, self.w, self.lib; r = self.rng
        cfg = {'mode': r.choice(('pet', 'pet', 'follow')), 'size': r.randrange(3), 'lang': r.choice(('auto', 'zh-TW', 'zh-CN', 'en')), 'hinted': r.random() < 0.5,
               'setup_asked': r.random() < 0.6, 'fps': r.choice((30, 60, 60, 90, 120)), 'idle_fps': r.choice((15, 30, 60)), 'toggle_key': r.choice(('F9', 'F9', 'F8'))}
        if r.random() < 0.7: cfg['cross_cooldown'] = 5         # 常常跨螢幕
        for s in SWITCHES: cfg[s] = r.random() < 0.85
        m.CFG_PATH = os.path.join(self.tmp, 'settings.json'); m.LOG_PATH = os.path.join(self.tmp, 'error.log'); m.CC_PATH = w.cc; m.HERE = self.tmp
        with open(m.CFG_PATH, 'w', encoding='utf-8') as fh: json.dump(cfg, fh)
        m.RAINBOW_EVERY, m.ZEROG_EVERY = 60, 60                # 平均 10 分鐘一次太久了，等不到
        m.ON_ERROR.clear(); self.px.missing.clear(); lib.i18n.problems.clear()
        for mod in (m, self.H, self.px, self.PW): mod.time = self.clk
        w.install((m, self.P, self.PW), self.PW)
        real_log = lib.log
        def log(msg): real_log(msg); self.fail('寫進 error.log：' + msg.strip())
        m.log = log
        refresh = lib.refresh
        def checked(h):                                        # 小屋的定時同步會自己吞掉例外，這裡先記下來
            try: refresh(h)
            except Exception: self.fail('小屋重畫出錯\n' + traceback.format_exc()); raise
        self.H.House.refresh = checked
        M = self.tk.Misc
        M.after, M.after_idle, M.after_cancel = lib.after if self.real else (
            lambda *a: self.vafter(*a), lambda *a: self.vidle(*a), lambda *a: self.vcancel(*a))      # 包一層，才會像方法一樣帶著元件自己
        m.threading = threading if self.real else Later(self)
        for i in range(r.randrange(4)): self.new_window()
        self.note('開始 %s dpi=%d 螢幕=%s', cfg, w.dpi, w.mons)
        a = self.app = m.App()
        a.root.report_callback_exception = lambda *e: self.fail('Tk 事件出錯\n' + ''.join(traceback.format_exception(*e)))
        a.root.tk.createcommand('bgerror', lambda *e: self.fail('Tk 背景錯誤：%s %s' % (e, a.root.tk.globalgetvar('errorInfo'))))
        a.root.clipboard_clear = a.root.clipboard_append = lambda *x, **k: None      # 備援的 Tk 剪貼簿也不能碰真的
        self.real_quit = a.quit; a.quit = lambda: self.note('（按到說掰掰／Ctrl+Alt+Q，假裝沒關）')
        self.want_lw = not os.environ.get('CLAWD_TK_IMAGE')
        self.actors = [Actor(self, 'mouse'), Actor(self, 'world')]

    def finish(self):
        """不管現在在做什麼都直接關掉：關的途中不能出錯"""
        a = self.app
        if a and a.alive:
            self.note('關掉 Clawd')
            try: self.real_quit()
            except Exception: self.fail('關掉時出錯\n' + traceback.format_exc())
        try:
            with open(self.m.CFG_PATH, encoding='utf-8') as fh: saved = json.load(fh)
            if a and not self.failed and saved != a.cfg: self.fail('存檔的設定和用的不一樣 %s != %s' % (saved, a.cfg))
        except ValueError: self.fail('settings.json 壞了')
        for mod in (self.m, self.H, self.px, self.PW): mod.time = time
        M = self.tk.Misc; M.after, M.after_idle, M.after_cancel = self.lib.after
        self.m.ON_ERROR.clear(); self.app = None; self.actors = []; gc.collect()

    # ── 假時鐘 ──
    def vafter(self, wid, ms, func=None, *args):
        if ms == 'idle': ms = 0
        if wid._tclCommands is None: wid._tclCommands = []     # 真的 after 會在這個元件登記指令；元件關掉時指令跟著消失
        self.seq += 1; i = 'v%d' % self.seq
        heapq.heappush(self.vq, (self.clk.now + max(0, int(ms)) / 1000, self.seq, i, wid, func, args)); return i
    def vidle(self, wid, func, *args): return self.vafter(wid, 0, func, *args)
    def vcancel(self, wid, i):
        if not i: raise ValueError('id must be a valid identifier returned from after or after_idle')
        self.dead.add(i)

    def fire(self):
        _, _, i, wid, func, args = heapq.heappop(self.vq)
        if i in self.dead: self.dead.discard(i); return
        if wid._tclCommands is None: self.fail('視窗已經關掉，計時器還在等：%s（真的 Tk 會跳「invalid command name」錯誤）' % getattr(func, '__qualname__', func)); return
        try: func(*args)
        except Exception: self.fail('計時器出錯\n' + traceback.format_exc())

    def pending(self):
        """等著要跑的 after 工作：假時鐘是函式名稱，真時鐘只知道有幾個"""
        if self.real: return ['?'] * len(self.app.root.tk.splitlist(self.app.root.tk.call('after', 'info')))
        return [getattr(e[4], '__qualname__', '?') for e in self.vq if e[2] not in self.dead]

    def pump(self):
        """派送視窗事件和 Tk 的重排"""
        for _ in range(500):
            if not self.app.root.tk.dooneevent(self.lib.DONT_WAIT): return
        self.fail('Tk 事件一直處理不完')

    def run_fake(self):
        a, clk = self.app, self.clk; self.due = None
        def schedule(sec):
            if not (isinstance(sec, (int, float)) and 0 <= sec <= 1.5): self.fail('下一格排在 %r 秒後' % sec); sec = 0.1
            late = self.rng.random(); self.due = clk.now + max(0.001, sec) + (0.08 if late < 0.002 else late * 0.003)   # 偶爾卡一下
        a.schedule = schedule
        while not self.done:
            self.beat = time.perf_counter()
            if self.beat > self.deadline: break
            t = min([x.due for x in self.actors] + ([self.due] if self.due is not None else []) + ([self.vq[0][0]] if self.vq else []))
            clk.now = max(clk.now, t)
            if self.vq and self.vq[0][0] <= t: self.fire()
            elif self.due is not None and self.due <= t:
                self.due = None; a.tick(); self.pump(); self.check()
                if self.due is None: self.fail('沒有排下一格，Clawd 會停住')
            else:
                x = min(self.actors, key=lambda x: x.due); x.go(); self.pump()

    # ── 真時鐘 ──
    def run_real(self):
        a = self.app; tick = a.tick; self.end = min(self.deadline, time.perf_counter() + REAL_SECS) if self.max_steps is None else float('inf')
        def wrapped():
            tick(); self.beat = time.perf_counter()
            if not a.alive: return
            if a.by_after != self.was_after: self.was_after = a.by_after; self.switches += 1
            self.check()
            for x in self.actors:
                for _ in range(20):
                    if self.done or x.due > self.now(): break
                    x.go()
            if self.beat > self.end: self.done = True
            if self.done: self.real_quit()
        a.tick = wrapped
        self.was_after, self.switches = True, 0; self.real_ready = True
        a.mainloop()

    # ── 檢查 ──
    def stuck(self, name, on, limit, key=None):
        """on 連續成立超過 limit 秒（只算有在跑的格子）→ 失敗"""
        t, k = self.since.get(name, (0.0, key)); t = t + self.dt if on and k == key else 0.0
        self.since[name] = (t, key)
        if t > limit: self.fail('卡住了：%s 已經 %.1f 秒' % (name, t))

    def check(self):
        """每一格跑完後檢查。只在 tick 之後叫：動作和下一格之間本來就會有還沒套用的狀態"""
        a, w, u = self.app, self.w, self.P.user32; now = self.now()
        if not a.alive: self.fail('Clawd 自己關掉了'); return
        self.dt = min(0.5, now - self.last_t) if self.last_t else 0.0; self.last_t = now; see = not a.hidden
        if a.errors: self.fail('step() 出錯 %d 次' % a.errors)
        for k in ('fx', 'fy', 'vx', 'vy', 'spin_a', 'spin_w'):
            v = getattr(a, k)
            if not (isinstance(v, (int, float)) and math.isfinite(v) and abs(v) < 1e6): self.fail('%s 不正常：%r' % (k, v)); return
        cx, cy, pad = a.fx, a.fy - 6 * a.S, 14 * a.S
        out = see and not any(l - pad <= cx <= r + pad and t - pad <= cy <= b + 48 + pad for l, t, r, b in w.mons); on = bool(a.on and not a.air)
        self.stuck('跑出所有螢幕', out and not on, 6); self.stuck('站在視窗伸出螢幕外的那一段，看不到 Clawd', out and on, 6)
        # 狀態
        pet = see and a.mode == 'pet'; free = pet and not (a.held or a.burrow or a.zerog_until)
        if 1 not in w.btn and (a.held or a.press): self.fail('滑鼠放開了還拎著／按著 held=%s press=%s' % (a.held, a.press))
        self.stuck('鑽地 %s' % (a.burrow[0] if a.burrow else ''), bool(see and a.burrow), {'show': a.show_dur}.get(a.burrow and a.burrow[0], 1.0) + 0.6, a.burrow)
        self.stuck('反應 %s' % a.react_kind, see and now < a.react_until and a.react_kind != 'pet' and not a.burrow, 6, a.react_t0)
        if a.react_until - now > 6: self.fail('反應 %s 還要 %.1f 秒' % (a.react_kind, a.react_until - now))
        self.stuck('在空中', free and a.air, 12)
        self.stuck('準備起跳', pet and a.launch is not None, 1.5, a.launch); self.stuck('跟隨模式還留著起跳的速度', a.mode == 'follow' and a.launch is not None, 0.3)
        self.stuck('無重力時間到了沒結束', pet and not a.held and not a.burrow and 0 < a.zerog_until < now, 0.6)
        if a.zerog_until - now > 30.1: self.fail('無重力還要 %.1f 秒' % (a.zerog_until - now))
        self.stuck('沒在飄還歪著', free and not a.air and bool(a.spin_a or a.spin_w), 0.6)
        self.stuck('沒有全螢幕還躲著', a.hidden and not (w.fs and a.fullscreen_hide), 2)
        self.stuck('全螢幕卻沒有躲', see and w.fs and a.fullscreen_hide and not a.fs_snooze, 3.5)
        for e in a.tower: self.stuck('小 Clawd 離開 ' + e['id'], see and e['leave'] is not None, 8, e['leave'])
        if len(self.since) > 300: self.since = {k: v for k, v in self.since.items() if v[0]}
        self.stuck('泡泡', see and not a.burrow and a.bubble is not None, 13, a.bubble and a.bubble._w)
        mn = a.menu
        if mn and mn.closed: self.fail('選單關了 app.menu 還留著')
        self.stuck('右鍵選單（沒人碰）', bool(mn), 31, mn and (mn.win._w, mn.t_last)); self.stuck('不該有選單（躲起來或跟隨模式）', bool(mn) and (a.hidden or a.mode != 'pet'), 0.3)
        self.stuck('首次詢問關了還留著', bool(a.setup and a.setup.closed), 0.3)
        # 視窗
        vis = bool(u.IsWindowVisible(a.hwnd))
        if vis != see: self.fail('視窗%s，但 hidden=%s' % ('看得見' if vis else '看不見', a.hidden)); return
        if see and a.geom:
            r = self.P.RECT(); u.GetWindowRect(a.hwnd, ctypes.byref(r)); W, HH = self.m.GW * a.S, self.m.GH * a.S
            got, want = (r.l, r.t, r.r - r.l, r.b - r.t), (*a.geom, W, HH)
            self.stuck(('' if self.want_lw else 'Tk 圖片輸出：') + '視窗位置或大小不對 %s，應該是 %s' % (got, want) if got != want else '視窗位置', got != want, 0.3)
        self.stuck('塔該出現卻沒有（或反過來）', bool(see and a.tower) != bool(a.tw_shown and u.IsWindowVisible(a.tw_hwnd)), 0.5)
        if self.want_lw:
            if not a.lw or not a.tw_lw: self.fail('被意外退回 Tk 圖片輸出 lw=%s tw_lw=%s' % (a.lw, a.tw_lw)); return
            self.stuck('畫面交不出去', a.lw.bad is not None or a.tw_lw.bad is not None, 0.2)
        elif a.lw or not a.img: self.fail('強制走退路卻不是 Tk 圖片'); return
        # 設定、文字、背景工作
        if a.cfg.get('mode') != a.mode or a.cfg.get('size') != a.size: self.fail('設定沒跟上 %s／%s %s／%s' % (a.cfg.get('mode'), a.mode, a.cfg.get('size'), a.size))
        if a.S != max(2, round(([2, 3, 4] if a.mode == 'follow' else [3, 4, 5])[a.size] * a.f)): self.fail('倍率 S=%s 和大小、模式對不上' % a.S)
        if self.px.missing: self.fail('字表沒有這些字：' + ''.join(sorted(self.px.missing)))
        if self.lib.i18n.problems: self.fail('語言檔 %s' % self.lib.i18n.problems)
        jobs = self.pending()
        for name, n in collections.Counter(jobs).items():
            if n > (12 if self.real else 2): self.fail('after 工作越排越多：%s 有 %d 份' % (name, n))
        extra = [c for c in a.root.winfo_children() if isinstance(c, self.tk.Toplevel)
                 and c not in (a.tw, a.bubble, a.house and a.house.win, a.menu and a.menu.win, a.setup and a.setup.win)]
        if extra: self.fail('有沒人管的視窗 %s' % extra)
        if self.step - self.pix_step >= PIXELS_EVERY: self.pix_step = self.step; self.pixels()

    def pixels(self):
        """視窗真正顯示的內容（PrintWindow）：要有東西，而且和交出去的點陣圖每個像素一樣"""
        a = self.app
        if a.hidden or a.burrow: return
        W, HH = self.m.GW * a.S, self.m.GH * a.S; want = None
        if a.lw: b = bytes(a.lw.view); want = bytearray(W * HH * 3); want[0::3], want[1::3], want[2::3] = b[2::4], b[1::4], b[0::4]
        for _ in range(5):
            got = self.P.window_pixels(a.hwnd, W, HH)
            if got and any(got) and (want is None or got == want): return
        self.fail('視窗是空的' if not got or not any(got) else '視窗顯示的和畫的不一樣')

    # ── 資源 ──
    def measure(self):
        class MEM(ctypes.Structure): _fields_ = [('cb', ctypes.c_ulong), ('faults', ctypes.c_ulong)] + [('v%d' % i, ctypes.c_size_t) for i in range(9)]
        gc.collect(); mem = MEM(); mem.cb = ctypes.sizeof(mem); k = ctypes.WinDLL('kernel32'); p = ctypes.c_void_p(-1)
        k.K32GetProcessMemoryInfo(p, ctypes.byref(mem), mem.cb); a = self.app; tk_ = a.root.tk; pv = len(a.house.pv_cache) if a.house else 0
        g = self.PW._u32.GetGuiResources
        return {'GDI': g(p, 0), 'USER': g(p, 1), '記憶體 MB': round(mem.v8 / 2 ** 20, 1), 'Tk 圖片': len(tk_.splitlist(tk_.call('image', 'names'))) - pv,
                'Tcl 指令': len(tk_.splitlist(tk_.call('info', 'commands'))), 'after 工作': len(self.pending())}

    def settle(self):
        """收拾成同一個樣子再量資源，才比得出有沒有越來越多"""
        a, w = self.app, self.w
        self.note('收拾、量資源'); self.settling = True; w.fs = False; w.keys.clear()
        for b in sorted(w.btn): self.release(b)
        a.close_menu(); a.close_hint(); self.cc_write(None)
        if a.setup: a.setup.activate(('btn', 'later'))
        yield 1.5
        a.end_dnd(); a.stop_zerog(); a.set_mode('pet'); a.set_size(1); a.open_house(); yield 0.6
        a.house.hide(); yield 6.0
        a.close_hint(); a.close_menu(); yield 1.0
        self.samples.append(self.measure()); self.settling = False

    def leaks(self):
        s = self.samples[1:]                                   # 第一次還在暖機（字型、快取）
        if len(s) < 4 or self.failed: return
        n = max(1, len(s) // 3)
        for k, lim in GROWTH.items():               # 最後三分之一裡最少的，還是比前三分之一最多的多出這麼多
            lo, hi = max(x[k] for x in s[:n]), min(x[k] for x in s[-n:])
            if hi - lo > lim: self.fail('%s 越來越多：%s' % (k, [x[k] for x in self.samples]))

    # ── 模擬的滑鼠、鍵盤：事件照真的規則給「游標下面那個視窗」，按住時一直給按下去的那個 ──
    def top(self, x, y):
        """螢幕 (x, y) 最上面的是誰：(名字, 元件, 元件左上角)"""
        a = self.app
        mn = a.menu
        if mn and not mn.closed and mn.contains_screen(x, y): return 'menu', mn.cv, mn.origin
        for name, win in (('setup', a.setup and not a.setup.closed and a.setup.win), ('bubble', a.bubble)):
            if win and win.winfo_ismapped():
                ox, oy = win.winfo_rootx(), win.winfo_rooty()
                if ox <= x < ox + win.winfo_width() and oy <= y < oy + win.winfo_height():
                    c = win; kid = True
                    while kid:                                 # 往下找到最裡面的元件（泡泡上的連結）
                        kid = next((k for k in c.winfo_children() if k.winfo_rootx() <= x < k.winfo_rootx() + k.winfo_width()
                                    and k.winfo_rooty() <= y < k.winfo_rooty() + k.winfo_height()), None); c = kid or c
                    return name, c, (c.winfo_rootx(), c.winfo_rooty())
        if self.on_pet(x, y): return 'pet', a.cv, a.geom
        h = a.house
        if h and h.win.state() == 'normal':
            ox, oy = h.cv.winfo_rootx(), h.cv.winfo_rooty()
            if ox <= x < ox + h.cv.winfo_width() and oy <= y < oy + h.cv.winfo_height(): return 'house', h.cv, (ox, oy)
        return None

    def on_pet(self, x, y):
        """點得到 Clawd 嗎：不透明的像素才算"""
        a = self.app
        if a.hidden or a.mode != 'pet' or not a.geom: return False
        gx, gy, W, HH = x - a.geom[0], y - a.geom[1], self.m.GW * a.S, self.m.GH * a.S
        if not (0 <= gx < W and 0 <= gy < HH): return False
        if a.lw: return bool(a.lw.size == (W, HH) and a.lw.view[(gy * W + gx) * 4 + 3])
        return bool(a.img) and self.app.root.tk.call(a.img, 'get', gx, gy) != (255, 0, 254)

    def send(self, who, seq, **kw):
        _, wid, (ox, oy) = who
        try:
            if not wid.winfo_exists(): return
        except self.tk.TclError: return
        x, y = self.w.cur
        wid.event_generate(seq, x=x - ox, y=y - oy, rootx=x, rooty=y, **kw)

    def refresh_grab(self):
        """按住的時候視窗被藏起來或關掉：真的 Windows 會收回滑鼠，之後的放開它收不到"""
        if self.grab and (not self.grab[1].winfo_exists() or not self.grab[1].winfo_viewable()): self.grab = None
        if self.grab and self.grab[0] == 'pet' and self.app.geom: self.grab = ('pet', self.app.cv, self.app.geom)

    def move(self, x, y):
        w = self.w; p = w.clamp(x, y)
        if p == w.cur: return
        w.cur = p; w.li += 1; self.refresh_grab()
        to = self.grab or self.top(*p)
        if self.over and (not to or to[1] is not self.over[1]): self.send(self.over, '<Leave>')
        self.over = to
        if to: self.send(to, '<Motion>', state=(0x100 if 1 in w.btn else 0) | (0x400 if 2 in w.btn else 0))

    def press(self, b=1):
        w = self.w
        if b in w.btn: return
        to = self.top(*w.cur); w.btn.add(b); w.li += 1; self.note('按下%s %s %s', '左右'[b - 1], to and to[0], w.cur)
        if to and to[0] == 'pet' and b == 2: w.fg = True       # 新開的選單會拿到焦點
        elif self.app.menu and (not to or to[0] not in ('menu', 'pet')): self.blur()
        if not self.grab: self.grab = to or ('desk', self.app.root, (0, 0))
        if to: self.send(to, '<ButtonPress-%d>' % (1 if b == 1 else 3))

    def release(self, b=1):
        w = self.w
        if b not in w.btn: return
        self.refresh_grab(); to = self.grab or self.top(*w.cur); w.btn.discard(b); w.li += 1; self.note('放開%s %s %s', '左右'[b - 1], to and to[0], w.cur)
        if not w.btn: self.grab = None
        if to and to[0] != 'desk': self.send(to, '<ButtonRelease-%d>' % (1 if b == 1 else 3), state=0x100 if b == 1 else 0x400)

    def blur(self):
        """焦點跑到別的視窗：選單會收到 FocusOut"""
        mn = self.app.menu
        if mn and not mn.closed and self.w.fg: self.w.fg = False; mn.win.event_generate('<FocusOut>')

    def key(self, win, k): self.w.li += 1; self.note('按鍵 %s', k); win.event_generate(k)

    def glide(self, x, y, secs):
        x0, y0 = self.w.cur; n = max(1, int(secs * 60))
        for i in range(1, n + 1): self.move(x0 + (x - x0) * i / n, y0 + (y - y0) * i / n); yield

    # ── 共用 ──
    def new_window(self):
        r, w = self.rng, self.w; m = r.choice(w.mons); W, HH = r.randrange(200, 1100), r.randrange(80, 700)
        x, y = r.randrange(m[0] - 100, m[2] - 150), r.randrange(m[1] - 20, m[3] - 40); a = self.app
        if a and r.random() < 0.6: x, y = round(a.fx) - r.randrange(W), round(a.fy) - r.randrange(60, 420)       # 放在 Clawd 上方跳得到的地方，不然很少站上去
        if not w.reachable((x, y, x + W, y + HH)): x, y = m[0] + 40, m[1] + 200
        w.wins.insert(r.randrange(len(w.wins) + 1), {'h': w.next_h, 'r': (x, y, x + W, y + HH), 'ok': True, 'zoom': False}); w.next_h += 1

    def cc_write(self, data):
        p = self.w.cc
        if data is None:
            if os.path.exists(p): os.remove(p)
            return
        with open(p, 'w', encoding='utf-8') as fh: fh.write(data if isinstance(data, str) else json.dumps(data))
        t = self.clk.time(); os.utime(p, (t, t))

    def pet_point(self):
        """Clawd 身上隨便一點"""
        a, r = self.app, self.rng; x, y = round(a.fx), round(a.fy - 7 * a.S)
        for _ in range(8):
            q = x + r.randrange(-7 * a.S, 7 * a.S), y + r.randrange(-3 * a.S, 6 * a.S)
            if self.on_pet(*q): return q
        return x, y


# ───────────────────────── 猴子 ─────────────────────────
class Actor:
    """一隻猴子：動作是產生器，yield 秒數（不寫＝一格 1/60 秒）就等一下再繼續"""
    MOUSE = {'pet': (('click', 5), ('spam', 1), ('stroke', 2), ('hover', 1), ('drag', 7), ('wander', 3), ('rclick', 1), ('popup', 1)),
             'house': (('house_hover', 3), ('house_click', 8), ('house_double', 1), ('house_slide', 2), ('house_leave', 1), ('house_keys', 2), ('house_cut', 1)),
             'menu': (('menu_hover', 4), ('menu_click', 4), ('menu_keys', 4), ('menu_out', 1), ('menu_wait', 0.3), ('rclick', 2))}
    WORLD = {'pet': (('f9', 3), ('combo', 3), ('fullscreen', 3), ('cc', 7), ('window', 7), ('monitors', 1), ('settings', 4), ('dnd', 1), ('surprise', 3), ('recall', 1),
                     ('error', 0.5), ('power', 0.5), ('catch', 7), ('idle', 1), ('jump', 0.4)),
             'house': (('house_toggle', 3), ('house_show', 1), ('settings', 1), ('lang', 1), ('f9', 1)),
             'menu': (('menu_cut', 1), ('blur', 1), ('f9', 0.6), ('fullscreen', 0.6), ('settings', 1), ('dnd', 0.6))}

    def __init__(self, s, who):
        self.s, self.who = s, who; self.r = random.Random('%d %s' % (s.seed, who)); self.gen = None; self.due = s.now() + 0.3; self.next_settle = SETTLE_EVERY
        table = self.MOUSE if who == 'mouse' else self.WORLD
        self.sets = [table[k] for k in (('pet', 'pet', 'house', 'menu') if s.only == 'all' else (s.only,))]

    def go(self):
        s = self.s
        try:
            if self.gen is None:
                if s.settling or s.quiet > s.now(): self.due = s.now() + 0.2; return       # 正在收拾、正在發呆：先不要動
                if s.max_steps is not None and s.step >= s.max_steps: s.done = True; return
                self.gen = self.pick()
            wait = next(self.gen); wait = 1 / 60 if wait is None else wait
            self.due = s.now() + (0.1 + (wait - 0.1) * 0.3 if s.real and wait > 0.1 else wait)      # 真時鐘不等那麼久，才玩得到夠多動作
        except StopIteration:
            self.gen = None; self.due = s.now() + (self.r.choice((0, 0, 0.02, 0.1, 0.4, 1.5)) if self.who == 'mouse' else self.r.expovariate(1.2)) * (0.25 if self.s.real else 1)
        except Exception:
            s.fail('動作做到一半出錯\n' + traceback.format_exc())

    def pick(self):
        s, r = self.s, self.r
        if self.who == 'world' and not s.real and s.step >= self.next_settle: self.next_settle += SETTLE_EVERY; return s.settle()
        a = s.app; s.trace.update(repr((round(a.fx), round(a.fy), a.mode, a.beh, a.hidden)).encode())     # 指紋也看 Clawd 的狀態，不只看猴子做了什麼
        s.step += 1; names = r.choice(self.sets)
        if self.who == 'mouse' and s.w.btn and r.random() < 0.8: name = 'holding'                                     # 還按著：放開，或按著繼續亂動
        else: name = r.choices([n for n, _ in names], [v for _, v in names])[0]
        if name.startswith('house_') and self.who == 'mouse' and not (s.app.house and s.app.house.is_open()): name = 'house_show'
        if name.startswith('menu_') and self.who == 'mouse' and not s.app.menu: name = 'rclick'
        s.note('[%s] %s', '滑鼠' if self.who == 'mouse' else '世界', name)
        return getattr(self, name)()

    # ── 滑鼠：本體 ──
    def click(self):
        s, r = self.s, self.r
        for _ in range(r.choice((1, 1, 2))):
            s.move(*s.pet_point()); s.press()
            if r.random() < 0.7: yield r.uniform(0.01, 0.15)                 # 不等＝兩格之間就按下又放開
            s.release(); yield r.uniform(0.02, 0.3)

    def spam(self):
        for _ in range(self.r.randrange(8, 25)):
            self.s.move(*self.s.pet_point()); self.s.press(); yield 0.03; self.s.release(); yield self.r.uniform(0.02, 0.2)

    def stroke(self):
        s, r = self.s, self.r
        for _ in range(r.randrange(3, 12)): yield from s.glide(*s.pet_point(), 0.08)

    def hover(self): self.s.move(*self.s.pet_point()); yield self.r.uniform(1, 9)

    def wander(self):
        s, r = self.s, self.r; m = r.choice(s.w.mons); yield from s.glide(r.randrange(m[0], m[2]), r.randrange(m[1], m[3]), r.uniform(0.02, 1.2))

    def drag(self):
        s, r = self.s, self.r
        s.move(*s.pet_point()); s.press()
        if r.random() < 0.8: yield
        for _ in range(r.randrange(1, 5)):
            if r.random() < 0.3: yield from self.shake()
            else: yield from self.wander()
        if r.random() < 0.75: s.release()                                    # 不然就一直按著，去做別的

    def popup(self):
        """首次詢問的對話框、泡泡：點、拖、按鍵；都沒有就亂晃"""
        s, r = self.s, self.r; d, b = s.app.setup, s.app.bubble
        if d and not d.closed:
            k = r.random()
            if k < 0.2: s.key(d.win, r.choice(('<Return>', '<Escape>'))); yield; return
            x, y, w, h, _ = r.choice(d.regions) if k < 0.8 else (3, 3, 10, 10, None)          # 按在空白處是拖著走
            s.move(d.win.winfo_rootx() + (x + w // 2) * d.N, d.win.winfo_rooty() + (y + h // 2) * d.N); s.press(); yield 0.05
            if k >= 0.8: yield from self.wander()
            s.release(); yield 0.1
        elif b: s.move(b.winfo_rootx() + b.winfo_width() // 2, b.winfo_rooty() + r.randrange(5, max(6, b.winfo_height() - 4))); s.press(); yield 0.03; s.release()
        else: yield from self.wander()

    def shake(self):
        s = self.s; x, y = s.w.cur; d = self.r.randrange(80, 400)
        for i in range(self.r.randrange(4, 12)): yield from s.glide(x + (d if i % 2 else -d), y, 0.06)

    def holding(self):
        r = self.r; k = r.random()
        if k < 0.6: self.s.release(r.choice(sorted(self.s.w.btn))); yield
        elif k < 0.8: yield from self.wander()
        elif k < 0.9: yield from self.shake()
        else: yield r.uniform(0.1, 3)

    # ── 滑鼠和鍵盤：選單 ──
    def rclick(self):
        s, r = self.s, self.r; s.move(*s.pet_point()); s.press(2); yield r.uniform(0.02, 0.2)
        if r.random() < 0.15: yield from self.wander()                       # 按著右鍵拖走才放開
        s.release(2); yield r.uniform(0.05, 0.3)

    def row(self):
        """選單隨便一列的正中間（螢幕座標）；選單剛好關了就回傳現在的位置"""
        mn = self.s.app.menu; rows = mn.rects() if mn else []
        if not rows: return self.s.w.cur
        _, _, x, y, w, h = self.r.choice(rows); return mn.origin[0] + (x + w // 2) * mn.n, mn.origin[1] + (y + h // 2) * mn.n

    def menu_hover(self):
        for _ in range(self.r.randrange(1, 7)): yield from self.s.glide(*self.row(), self.r.choice((0.01, 0.1, 0.4)))

    def menu_click(self):
        s, r = self.s, self.r; b = r.choice((1, 1, 2)); yield from s.glide(*self.row(), 0.1); s.press(b)
        if r.random() < 0.6: yield 0.05
        if r.random() < 0.2: s.move(*self.row())                             # 按在一項、放在另一項
        s.release(b); yield 0.05

    def menu_keys(self):
        for _ in range(self.r.randrange(1, 9)):
            mn = self.s.app.menu
            if not mn: return
            self.s.key(mn.win, self.r.choice(('<Up>', '<Down>', '<Down>', '<Left>', '<Right>', '<Right>', '<Return>', '<Escape>', 'x')))
            if self.r.random() < 0.7: yield 0.05

    def menu_out(self): yield from self.wander(); self.s.press(); yield self.r.choice((0.01, 0.08, 0.2)); self.s.release(); yield 0.1

    def menu_wait(self): yield self.r.uniform(1, 32) if not self.s.real else 1

    # ── 滑鼠和鍵盤：小屋 ──
    def spot(self):
        """小屋隨便一個感應區裡的一點（螢幕座標）"""
        h = self.s.app.house; r = self.r
        if not h.regions: return self.s.w.cur
        x, y, w, hh, rid = r.choice(h.regions); self.s.note('對準 %s', rid)
        return h.cv.winfo_rootx() + round((x + r.uniform(0.1, 0.9) * w) * h.N), h.cv.winfo_rooty() + round((y + r.uniform(0.1, 0.9) * hh) * h.N)

    def house_show(self):
        a = self.s.app; a.open_house(); yield 0.1

    def house_hover(self):
        for _ in range(self.r.randrange(1, 5)): yield from self.s.glide(*self.spot(), 0.1); yield self.r.choice((0, 0.15, 0.5))

    def house_click(self, n=1):
        s, r = self.s, self.r; s.move(*self.spot())
        for _ in range(n):
            s.press()
            if r.random() < 0.6: yield r.uniform(0.01, 0.15)
            s.release(); yield r.uniform(0.02, 0.2)

    def house_double(self): return self.house_click(2)

    def house_slide(self): self.s.move(*self.spot()); self.s.press(); yield from self.s.glide(*self.spot(), 0.2); self.s.release()

    def house_leave(self): self.s.move(*self.spot()); self.s.press(); yield from self.wander(); self.s.release()

    def house_cut(self):
        """按到一半就關掉，馬上又打開"""
        s = self.s; s.move(*self.spot()); s.press(); yield self.r.choice((0, 0.05)); s.app.house.hide(); yield self.r.choice((0, 0.1, 0.5)); s.app.open_house(); yield 0.05; s.release()

    def house_keys(self):
        s, r = self.s, self.r; h = s.app.house
        for _ in range(r.randrange(1, 6)):
            k = r.choice(('wheel', 'wheel', '<Tab>', '<Return>', '<space>', 'a', '<Escape>'))
            if k == 'wheel': h.cv.event_generate('<MouseWheel>', delta=r.choice((-120, 120)))
            else: s.key(h.win, k)
            yield 0.03

    # ── 世界 ──
    def f9(self):
        s = self.s; hk = s.app.hk; s.w.li += 1
        if hk.ok:
            if hk.on: hk.pressed = True; hk.on_hit()                         # 躲起來時 F9 還給別的程式
            yield
        else: s.w.keys.add(hk.vk); yield 0.12; s.w.keys.discard(hk.vk)

    def combo(self):
        s = self.s; vk = self.r.choice((0x43, 0x43, 0x48, 0x48, 0x51)); s.note('Ctrl+Alt+%c', vk); s.w.li += 1
        s.w.keys |= {0x11, 0x12}; yield 0.05; s.w.keys.add(vk); yield self.r.choice((0.02, 0.15)); s.w.keys -= {0x11, 0x12, vk}

    def fullscreen(self):
        s = self.s; s.w.fs = not s.w.fs; s.note('全螢幕 %s', s.w.fs); yield
        if s.w.fs and self.r.random() < 0.8: yield self.r.uniform(0.1, 5); s.w.fs = False; s.note('全螢幕結束')

    def cc(self):
        s, r = self.s, self.r; t = s.clk.time(); k = r.random()
        if k < 0.15: s.cc_write(None); s.note('狀態檔沒了')
        elif k < 0.2: s.cc_write(r.choice(('{壞掉', '[]', '{"sessions": 3}', '{"sessions": {"a": 1, "b": {"ts": "x", "agents": [1]}}}'))); s.note('狀態檔壞掉')
        else:
            ses = {}
            for i in range(r.choice((1, 1, 2))):
                ag = {'a%d' % j: {'state': r.choice(CC_STATES), 'start': t - j, 'ts': t - r.choice((0, 0, 0, 599)), 'oops': t if r.random() < 0.15 else 0} for j in range(r.choice((0, 0, 1, 2, 3, 5)))}
                ses['s%d' % i] = {'state': r.choice(CC_STATES), 'ts': t - r.choice((0, 0, 0, 118)), 'oops': t if r.random() < 0.2 else 0, 'agents': ag}
            s.cc_write({'sessions': ses}); s.note('Claude %s', [(v['state'], len(v['agents'])) for v in ses.values()])
        yield 0.6

    def window(self):
        s, r = self.s, self.r; w = s.w; k = r.random(); on = w.win(s.app.on) if s.app.on else None
        if not w.wins or (k < 0.2 and len(w.wins) < 6): s.new_window(); yield; return
        v = on if on and r.random() < 0.7 else r.choice(w.wins)              # 常常挑 Clawd 站著的那個
        if k < 0.35: w.wins.remove(v); s.note('關掉視窗')
        elif k < 0.45: v['zoom'] = not v['zoom']
        elif k < 0.55: v['ok'] = not v['ok']
        elif k < 0.62: w.wins.remove(v); w.wins.insert(0, v)
        else:                                                                # 拖著走
            dx, dy = r.randrange(-25, 26), r.randrange(-15, 16)
            for _ in range(r.randrange(1, 40)):
                a, b, c, d = v['r']; to = (a + dx, b + dy, c + dx, d + dy)
                if not w.reachable(to): break
                v['r'] = to; yield
        yield

    def monitors(self):
        s = self.s; s.w.mons = self.r.choice(LAYOUTS); s.note('螢幕換成 %s', s.w.mons); s.w.cur = s.w.clamp(*s.w.cur)
        for v in s.w.wins:                                                   # 不見的螢幕上的視窗，Windows 會搬回來
            a, b, c, d = v['r']; m = s.w.mon(a, b)
            if not s.w.reachable(v['r']): v['r'] = (m[0] + 40, m[1] + 200, m[0] + 40 + c - a, m[1] + 200 + d - b)
        yield

    def settings(self):
        s, r = self.s, self.r; a = s.app; k = r.random()
        if k < 0.4: i = r.randrange(3); s.note('大小 %d', i); a.set_size(i)
        elif k < 0.6: key, v = r.choice((('fps', 30), ('fps', 60), ('fps', 90), ('fps', 120), ('idle_fps', 15), ('idle_fps', 60))); s.note('%s %d', key, v); a.set_fps(key, v)
        elif k < 0.95: x = r.choice(SWITCHES); s.note('切換 %s', x); getattr(a, 'toggle_' + x)()
        else: s.note('恢復預設'); a.reset_defaults()
        yield

    def dnd(self):
        a = self.s.app
        if a.dnd_on() and self.r.random() < 0.7: a.end_dnd()
        else: a.set_dnd(self.r.choice((30, 60, None)))
        yield self.r.uniform(0, 3)

    def surprise(self):
        a = self.s.app
        if self.r.random() < 0.3: a.start_rainbow()
        else: a.start_zerog()
        yield

    def catch(self):
        """等一個很短的時機（蹲下要跳、鑽地、落地…），剛好在那時候搗亂"""
        a, r = self.s.app, self.r
        what, on = r.choice((('要起跳', lambda: a.launch), ('要起跳', lambda: a.launch), ('在鑽地', lambda: a.burrow), ('站在視窗上', lambda: a.on and not a.air), ('站在視窗上', lambda: a.on and not a.air), ('在空中', lambda: a.air), ('在飄', lambda: a.zerog_until),
                             ('被拎著', lambda: a.held), ('小 Clawd 跳下去', lambda: any(e.get('jump') for e in a.tower)), ('有反應', lambda: a.effects)))
        if a.mode == 'follow': yield from self.f9()                           # 這些都是桌寵模式才有的
        if what == '要起跳': self.s.new_window(); self.s.cc_write(None)       # Claude 在忙、頭上有小 Clawd 時不會跳
        for i in range(60 if self.s.real else 1200):
            if on(): break
            if what == '要起跳' and i % 60 == 30 and a.beh in ('idle', 'walk', 'sit'): a.beh = 'climb'     # 不等它自己（pick_behavior）抽到，太少了
            yield
        else: return
        do = r.choice(('f9', 'f9', 'combo', 'fullscreen', 'dnd', 'settings', 'surprise', 'monitors', 'cc', 'recall', 'window', 'jump')); self.s.note('趁%s的時候 %s', what, do)
        yield from getattr(self, do)()

    def recall(self): self.s.app.recall(); yield self.r.choice((0, 0.3, 1.0))

    def error(self): self.s.app.on_error(); yield                            # log() 寫例外時叫的那個：跌一跤＋泡泡

    def power(self): self.s.w.battery = self.r.choice((None, False, True)); yield

    def idle(self):
        s = self.s; t = 1 if s.real else self.r.choice((15, 40, 100, 320)); s.note('發呆 %d 秒', t); s.quiet = s.now() + t; yield t

    def jump(self):
        """電腦睡著又醒來：時鐘一口氣跳很遠"""
        if not self.s.real: t = self.r.choice((5, 700, 4000)); self.s.note('睡著 %d 秒', t); self.s.clk.now += t
        yield

    def lang(self): c = self.r.choice(self.s.lib.i18n.available()); self.s.note('語言 %s', c); self.s.app.set_lang(c); yield

    def house_toggle(self):
        """開開關關：按 X、縮到最小"""
        s, r = self.s, self.r; a = s.app
        for _ in range(r.randrange(1, 5)):
            h = a.house
            if h and h.is_open():
                if r.random() < 0.2: s.note('小屋縮到最小'); h.win.iconify()
                else: s.note('小屋按 X'); h.win.tk.eval(h.win.protocol('WM_DELETE_WINDOW'))
            else: s.note('開小屋'); a.open_house()
            yield r.choice((0, 0.05, 0.2, 0.6))

    def menu_cut(self): self.s.app.close_menu(); yield

    def blur(self): self.s.blur(); yield


# ───────────────────────── 主程式 ─────────────────────────
class Lib: pass


def load(src):
    """載入要測的那一份（和 frames.py 一樣），留著會被換掉的原版函式"""
    import frames
    frames.ROOT = src; sys.path.insert(0, src)
    import tkinter as tk, _tkinter
    lib = Lib(); lib.m = frames.load_pet()
    import clawd_house, i18n, pixel_ui, pet_platform, platform_win
    lib.H, lib.i18n, lib.px, lib.P, lib.PW, lib.tk, lib.DONT_WAIT = clawd_house, i18n, pixel_ui, pet_platform, platform_win, tk, _tkinter.DONT_WAIT
    lib.platforms = platform_win.window_platforms
    lib.log, lib.refresh, lib.after = lib.m.log, clawd_house.House.refresh, (tk.Misc.after, tk.Misc.after_idle, tk.Misc.after_cancel)
    return lib


def report(s, args):
    """失敗的回報：從看門狗執行緒叫也可以"""
    kind = 'real' if s.real else 'fake'
    print('\n猴子抓到了：%s' % s.failed)
    print('\n種子 %d（%s 時鐘），第 %d 步。最後 %d 筆動作：' % (s.seed, kind, s.step, len(s.log)))
    for x in s.log: print('  ' + x)
    print('\n當時的狀態：'); print('\n'.join('  %s = %r' % kv for kv in s.snap.items()))
    env = "$env:CLAWD_TK_IMAGE='1'; " if os.environ.get('CLAWD_TK_IMAGE') else ''
    print('\n重跑：%spython -X utf8 tools\\monkey.py --seed %d --clock %s --only %s --steps %d%s' % (env, s.seed, kind, s.only, s.step + 5, ' --src ' + args.src if args.src else ''))
    sys.stdout.flush()


def main():
    ap = argparse.ArgumentParser(description='猴子測試：隨機亂玩 Clawd、小屋、右鍵選單')
    ap.add_argument('--seed', type=int, help='種子（第 n 回合用 種子+n）；沒給就隨機')
    ap.add_argument('--seconds', type=float, help='總共玩幾秒（預設 60）')
    ap.add_argument('--steps', type=int, help='只玩一回合、玩幾步（重跑用）')
    ap.add_argument('--only', choices=('all', 'pet', 'house', 'menu'), default='all')
    ap.add_argument('--clock', choices=('both', 'fake', 'real'), default='both', help='both＝兩種輪流')
    ap.add_argument('--src', help='要測的 src 資料夾（預設是這個專案的）')
    a = ap.parse_args()
    if hasattr(sys.stdout, 'reconfigure'): sys.stdout.reconfigure(encoding='utf-8', errors='replace')
    if sys.platform != 'win32': print('猴子測試只支援 Windows'); return 2
    if not hidden_desktop(): print('開不了看不見的桌面，不跑（不能在你的桌面上亂點）'); return 2
    seed = random.SystemRandom().randrange(10 ** 6) if a.seed is None else a.seed
    lib = load(os.path.abspath(a.src) if a.src else os.path.join(os.path.dirname(HERE), 'src'))
    before = user_files(); tmp = tempfile.mkdtemp(prefix='clawd_monkey_'); cur = [None]
    def tell(msg):
        if cur[0]: cur[0].fail(msg)
    guard(tmp, tell)
    threading.excepthook = lambda e: tell('背景執行緒出錯\n' + ''.join(traceback.format_exception(e.exc_type, e.exc_value, e.exc_traceback)))
    sys.unraisablehook = lambda e: tell('物件回收時出錯 %r %r' % (e.exc_value, e.object))
    def watchdog():
        while True:
            time.sleep(0.5); s = cur[0]
            limit = 4 if s and getattr(s, 'real_ready', False) else HANG
            if s and time.perf_counter() - s.beat > limit:
                s.failed = s.failed or '卡死：%d 秒沒有動靜（真時鐘的話，是沒有人排下一格）' % limit; s.snap = {}
                report(s, a); print('\n每個執行緒停在：'); sys.stdout.flush(); faulthandler.dump_traceback(sys.stdout)
                sys.stdout.flush(); shutil.rmtree(tmp, ignore_errors=True); os._exit(1)
    threading.Thread(target=watchdog, daemon=True).start()
    end = time.perf_counter() + (a.seconds or (1e9 if a.steps else 60)); total = n = 0; known = collections.Counter(); bad = False
    print('種子 %d，%s，%s 輸出' % (seed, a.only, 'Tk 圖片' if os.environ.get('CLAWD_TK_IMAGE') else 'UpdateLayeredWindow'))
    while time.perf_counter() < end and not bad:
        real = a.clock == 'real' or (a.clock == 'both' and n % 2 == 1)
        s = Round(lib, seed + n, a.only, real, a.steps or (None if real else FAKE_STEPS), end, tmp); t0 = time.perf_counter()
        try:
            try:
                s.start(); cur[0] = s; s.run_real() if real else s.run_fake()
                s.leaks()
            except Exception: s.fail('測試中途出錯\n' + traceback.format_exc())
            t_app = s.now() - s.t0; s.finish()
        finally: cur[0] = None
        n += 1; total += s.step; known.update({k: len(v) for k, v in s.known.items()}); bad = bool(s.failed)
        print('回合 %d：種子 %d，%s 時鐘，%d 步，Clawd 過了 %.0f 秒（實際 %.0f 秒），指紋 %s%s' % (
            n, s.seed, 'real' if real else 'fake', s.step, t_app, time.perf_counter() - t0, s.trace.hexdigest()[:8],
            '，' + '、'.join('%s %s→%s' % (k, s.samples[1][k], s.samples[-1][k]) for k in GROWTH) if len(s.samples) > 1 else '，FrameTimer／after 換了 %d 次' % s.switches if real and s.switches else ''))
        if bad: report(s, a)
        if a.steps: break
    changed = [k for k, v in user_files().items() if v != before[k]]
    if [k for k in changed if not k.startswith('Clawd')]: bad = True; print('你的檔案或設定在測試期間變了：%s' % changed)
    elif changed: print('提醒：%s 在測試期間變了。測試寫不到那裡，應該是正在跑的 Clawd 自己存的' % changed)
    else: print('你的設定、記錄、開機啟動、捷徑：跑前跑後一樣')
    for why, c in known.items(): print('已知的蟲（不算失敗，%d 步遇到）：%s' % (c, why))
    print('monkey: %s，共 %d 回合 %d 步' % ('找到問題' if bad else '沒有找到問題', n, total))
    shutil.rmtree(tmp, ignore_errors=True)
    return 1 if bad else 0


if __name__ == '__main__':
    code = main(); sys.stdout.flush(); os._exit(code)          # 直接結束：背景執行緒、看不見的桌面交給系統收
