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
    "partitionTransitions": "Regions", "agreesAt": "Regions", "applyFrontier": "Symbolic",
}
counters = {
    name: Counter(f"l___private_NetKATLean_Full_{module}_0__DyNetKAT_NetKAT_Full_{name}",
                  internal=True)
    for name, module in functions.items()
}

gdb.execute("run regions " + os.environ["DYNETKAT_PROFILE_INPUT"] + " 1")
if int(gdb.parse_and_eval("$_exitcode")) != 0:
    raise RuntimeError("Benchmark process failed")
for name, counter in counters.items():
    print(name, counter.count)
