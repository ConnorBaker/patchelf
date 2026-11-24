"""Create three otherwise working GNU libraries with distinguishable path observers."""
from pathlib import Path
import subprocess
import sys

repo, directory = (Path(s).resolve() for s in sys.argv[1:])
sys.path.insert(0, str(repo / 'editor/tests'))
from named_paths import independent_pool
from comparison import sections

directory.mkdir(exist_ok=True)
c = directory / 'lib.c'
c.write_text('#include <stdlib.h>\nint run(void) { return abs(41); }\nint libc_value(char const *s) { return atoi(s); }\n')
a, b, r = (directory / name for name in ('original.so','split.so','renamed.so'))
subprocess.run(['cc','-shared','-fPIC',c,'-Wl,-rpath,$ORIGIN/subdir','-Wl,--hash-style=both','-o',a],check=True)
data = a.read_bytes()
rows = sections(data)[2]
dynamic, = (row for row in rows if row[1] == 6)
strings = rows[dynamic[6]]
b.write_bytes(independent_pool(data, data[strings[4]:strings[4]+strings[5]], sections))
subprocess.run(['objcopy','--rename-section','.dynamic=.pkgdata',a,r],check=True)
for file in (a,b,r):
    answer = subprocess.check_output([sys.executable,'-c',
        'import ctypes,sys; x=ctypes.CDLL(sys.argv[1]); print(x.run(),x.libc_value(b"37"))',file])
    assert answer == b'41 37\n'
    print(file.name, answer.decode().strip())
