import gdb
import os

gdb.execute("set confirm off")
gdb.execute("set disable-randomization off")
gdb.execute("set exec-wrapper taskset -c 4")

class EdgeCalls(gdb.Breakpoint):
    total = 0
    setup = 0

    def stop(self):
        self.total += 1
        frame = gdb.newest_frame().older()
        while frame is not None:
            if frame.name() == "l_DyNetKAT_NetKAT_Full_prepareSilentRelations":
                self.setup += 1
                break
            frame = frame.older()
        return False

calls = EdgeCalls("l_DyNetKAT_NetKAT_Full_controlEdges", internal=True)
gdb.execute("run regions " + os.environ["DYNETKAT_PROFILE_INPUT"] + " 1")
if int(gdb.parse_and_eval("$_exitcode")) != 0 or calls.pending:
    raise RuntimeError("Could not count matched controlEdges calls")
print("controlEdges", calls.total, calls.setup)
