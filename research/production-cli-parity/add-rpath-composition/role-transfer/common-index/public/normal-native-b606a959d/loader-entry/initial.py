"""GDB batch script. Record actual mapped memory before startup and registers at real consumers."""
import json
from pathlib import Path

import gdb


def value(expression):
    return int(gdb.parse_and_eval(expression))


inferior = gdb.selected_inferior()
points = {}


def stopped(event):
    if isinstance(event, gdb.SignalEvent):
        points.update(signal=event.stop_signal,
                      fault_pc=hex(value("$pc") - bias)[2:],
                      fault_addr=hex(value("$_siginfo._sifields._sigfault.si_addr"))[2:])


def exited(event):
    if hasattr(event, "exit_code"):
        points["exit"] = event.exit_code


gdb.execute("starti")
auxv = Path(f"/proc/{inferior.pid}/auxv").read_bytes()
words = [int.from_bytes(auxv[i:i+8], "little") for i in range(0, len(auxv), 8)]
aux = dict(zip(words[::2], words[1::2]))
assert aux[9] == value("$pc") and aux[6] == 4096
bias = aux[9] - 0x20980
gdb.events.stop.connect(stopped)
gdb.events.exited.connect(exited)
for name, start, end in [("code", 0x1c2d0, 0x20a20), ("table", 0x3fe18, 0x3fe18 + 416),
                         ("zero", 0x408f4, 0x41400), ("heap", 0x41400, 0x42000)]:
    Path(name + ".bin").write_bytes(inferior.read_memory(bias + start, end - start).tobytes())

first = gdb.Breakpoint(f"*{bias + 0x1c3c4}")
second = gdb.Breakpoint(f"*{bias + 0x1c6b8}")
gdb.execute("continue")
assert value("$pc") == bias + 0x1c3c4
points["pltgot"] = hex(value("$x0"))[2:]
gdb.execute("continue")
if inferior.pid:
    pc = value("$pc") - bias
    points["next"] = hex(pc)[2:]
    if pc == 0x1c6b8:
        symtab = value("$x1")
        points["symtab"] = hex(symtab - bias)[2:] if symtab else "NULL"
        first.delete()
        second.delete()
        gdb.execute("continue")
        if inferior.pid and value("$pc") == bias + 0x85cc:
            points.update(guest_pc="85cc", guest_slot=hex(value("$x22") + 352 - bias)[2:],
                          guest_pointer=hex(value("$x1"))[2:])
else:
    points["next"] = "exit" + str(points["exit"])
print("TRACE " + json.dumps(points, sort_keys=True))
