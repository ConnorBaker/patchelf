"""Force either native dynamic lookup path by linking the corresponding table only."""
import hashlib, json, subprocess, sys, tempfile
from pathlib import Path
here=Path(__file__).resolve().parent
report={}
with tempfile.TemporaryDirectory() as tmp:
    for style,present,absent in [('sysv','(HASH)','(GNU_HASH)'),('gnu','(GNU_HASH)','(HASH)')]:
        lib=Path(tmp)/('lib'+style+'.so')
        subprocess.run(['cc','-fPIC','-shared','-nostdlib','-Wl,--build-id=none,--hash-style='+style,
                        '-Wl,-rpath,$ORIGIN,-soname,libtwo.so','-Wl,--version-script='+str(here/'versions.map'),
                        '-o',lib,here/'exports.c'],check=True)
        tags=subprocess.check_output(['readelf','-dW',lib],text=True)
        assert present in tags and absent not in tags
        report[style]=dict(sha256=hashlib.sha256(lib.read_bytes()).hexdigest(),
                           native=json.loads(subprocess.check_output([sys.executable,here/'native.py',lib],text=True)))
print(json.dumps(report,indent=2))
