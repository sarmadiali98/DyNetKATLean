import gdb
import os

gdb.execute("set confirm off")
gdb.execute("set disable-randomization off")
gdb.execute("set exec-wrapper taskset -c 4")

class Count(gdb.Breakpoint):
    def __init__(self, name):
        super().__init__(name, internal=True)
        self.total = self.closure = self.direct = 0

    def stop(self):
        self.total += 1
        frame = gdb.newest_frame().older()
        self.direct += int(frame is not None and frame.name() == "l_DyNetKAT_NetKAT_SPP_close")
        while frame is not None:
            if frame.name() == "l_DyNetKAT_NetKAT_SPP_close":
                self.closure += 1
                break
            frame = frame.older()
        return False

counts = {name: Count("l_DyNetKAT_NetKAT_SPP_" + name)
          for name in ["timesWithRoot", "joinRow", "plusWithRoot"]}
gdb.execute("run regions " + os.environ["DYNETKAT_PROFILE_INPUT"] + " 1")
if int(gdb.parse_and_eval("$_exitcode")):
    raise RuntimeError("Benchmark process failed")
for name, counter in counts.items():
    print(name, counter.total, counter.closure, counter.direct)
