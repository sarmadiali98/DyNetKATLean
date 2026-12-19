import gdb
import os

gdb.execute("set confirm off")
gdb.execute("set disable-randomization off")
gdb.execute("set exec-wrapper taskset -c 4")

class Count(gdb.Breakpoint):
    total = 0
    frontier = 0

    def stop(self):
        self.total += 1
        frame = gdb.newest_frame()
        while frame is not None:
            if "Full_applyFrontier" in (frame.name() or ""):
                self.frontier += 1
                break
            frame = frame.older()
        return False

names = {
    "applyFrontier": "l___private_NetKATLean_Full_Symbolic_0__DyNetKAT_NetKAT_Full_applyFrontier",
    "insertDiagram": "l___private_NetKATLean_Full_Symbolic_0__DyNetKAT_NetKAT_Full_insertDiagram",
    "combine": "l_DyNetKAT_NetKAT_Full_RegionSearch_combine",
    "image": "l_DyNetKAT_NetKAT_Full_RegionSearch_image",
}
counts = {name: Count(symbol, internal=True) for name, symbol in names.items()}
gdb.execute("run regions " + os.environ["DYNETKAT_PROFILE_INPUT"] + " 1")
if int(gdb.parse_and_eval("$_exitcode")):
    raise RuntimeError("Benchmark process failed")
for name, counter in counts.items():
    if counter.pending:
        raise RuntimeError(f"Unresolved breakpoint for {name}")
    print(name, counter.total, counter.frontier)
