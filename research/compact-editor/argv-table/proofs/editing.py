"""Emit the exact historic editor and public entry under the Legacy namespace."""
import sys
from pathlib import Path

base, candidate = [Path(arg).read_text() for arg in sys.argv[1:]]
start = "@[simp] private def afterInterpreterPrint"
stop = "theorem mainBytes_text"
shared = "private def line "
assert base[base.index(shared):base.index(start)] == candidate[candidate.index(shared):candidate.index(start)]
body = base[base.index(start):base.index(stop)]
export = "@[export editor_from_argv] "
assert body.count(export) == 1
print("namespace Legacy\n" + body.replace(export, "") + "end Legacy")
