import gdb
import os

gdb.execute("set confirm off")
gdb.execute("set disable-randomization off")
gdb.execute("set exec-wrapper taskset -c 4")

class Counter(gdb.Breakpoint):
    count = 0

    def stop(self):
        self.count += 1
        return False

functions = {
    "prepareSilentRelations": "l_DyNetKAT_NetKAT_Full_prepareSilentRelations",
    "applyFrontier": "l___private_NetKATLean_Full_Symbolic_0__DyNetKAT_NetKAT_Full_applyFrontier",
    "partitionTransitions": "l___private_NetKATLean_Full_Regions_0__DyNetKAT_NetKAT_Full_partitionTransitions",
    "agreesAt": "l___private_NetKATLean_Full_Regions_0__DyNetKAT_NetKAT_Full_agreesAt",
}
counters = {name: Counter(symbol, internal=True) for name, symbol in functions.items()}
gdb.execute("run regions " + os.environ["DYNETKAT_PROFILE_INPUT"] + " 1")
if int(gdb.parse_and_eval("$_exitcode")) != 0:
    raise RuntimeError("Benchmark process failed")
for name, counter in counters.items():
    if not counter.is_valid() or counter.pending:
        raise RuntimeError(f"No resolved breakpoint for {name}")
    print(name, counter.count)
