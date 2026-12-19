import gdb
import json
import os
import random
import signal
import threading

gdb.execute("set pagination off")
gdb.execute("set confirm off")
gdb.execute("set disable-randomization off")
gdb.execute("set exec-wrapper taskset -c 4")
gdb.execute("handle SIGINT stop print nopass")
gdb.execute("start regions " + os.environ["DYNETKAT_PROFILE_INPUT"] + " " + os.environ["DYNETKAT_PROFILE_COUNT"] + " > " + os.environ["DYNETKAT_PROFILE_TRIALS"])
pid = gdb.selected_inferior().pid
rng = random.Random(20261217)
with open(os.environ["DYNETKAT_PROFILE_STACKS"], "w") as out:
    for index in range(1, 321):
        interval = rng.uniform(0.006, 0.022)
        timer = threading.Timer(interval, os.kill, (pid, signal.SIGINT))
        timer.start()
        try:
            gdb.execute("continue", to_string=True)
        finally:
            timer.cancel()
            timer.join()
        if not gdb.selected_inferior().is_valid() or not gdb.selected_inferior().pid:
            raise RuntimeError("Inferior exited before all samples were collected")
        frame = gdb.newest_frame()
        frames = []
        while frame is not None and len(frames) < 64:
            frames.append(frame.name() or "?")
            frame = frame.older()
        out.write(json.dumps(dict(sample=index, requested_interval_ms=round(interval * 1000, 6), frames=frames)) + "\n")
gdb.execute("continue")
if int(gdb.parse_and_eval("$_exitcode")):
    raise RuntimeError("Benchmark process failed")
