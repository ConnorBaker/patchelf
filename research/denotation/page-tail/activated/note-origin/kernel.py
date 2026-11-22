"""Read PT_NOTE memory at the exec stop using the child's actual auxiliary vector."""
import ctypes
import json
import os
from pathlib import Path
import signal
import struct
import sys

file = Path(sys.argv[1]).resolve()
libc = ctypes.CDLL(None, use_errno=True)
libc.ptrace.argtypes = [ctypes.c_ulong, ctypes.c_ulong, ctypes.c_void_p, ctypes.c_void_p]
pid = os.fork()
if pid == 0:
    if libc.ptrace(0, 0, None, None) < 0:  # PTRACE_TRACEME
        os._exit(124)
    os.execv(file, [str(file)])
try:
    _, status = os.waitpid(pid, 0)
    assert os.WIFSTOPPED(status) and os.WSTOPSIG(status) == signal.SIGTRAP
    proc = Path("/proc") / str(pid)
    aux = dict(struct.iter_unpack("QQ", (proc/"auxv").read_bytes()))
    phoff, = struct.unpack_from("<Q", file.read_bytes(), 32)
    with (proc/"mem").open("rb", buffering=0) as mem:
        def read_at(address, size):
            mem.seek(address)
            data = mem.read(size)
            assert len(data) == size
            return data

        rows = [struct.unpack("<IIQQQQQQ", read_at(aux[3]+i*aux[4], aux[4])) for i in range(aux[5])]
        load = next(r for r in reversed(rows) if r[0] == 1 and r[2] <= phoff < r[2]+r[5])
        bias = aux[3] - (load[3]+phoff-load[2])
        notes = [read_at(bias+r[3], r[6]).hex() for r in rows if r[0] == 4]
    assert libc.ptrace(17, pid, None, None) == 0  # PTRACE_DETACH
    _, status = os.waitpid(pid, 0)
    pid = 0
    print(json.dumps({"exit": os.waitstatus_to_exitcode(status), "page": aux[6], "notes": notes}))
finally:
    if pid:
        try:
            os.kill(pid, signal.SIGKILL)
            os.waitpid(pid, 0)
        except ProcessLookupError:
            pass
