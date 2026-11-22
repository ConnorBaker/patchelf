from paired import *
import runpy
m=runpy.run_path(str(r/'research/production-cli-parity/add-rpath-composition/package.py'))
for name,f in [('lean',selected),('candidate',ed)]:
 m['PINNED'][name]=suite.digest(f)
put('cwd.json.gz',m['run']({'upstream':kit.REFERENCE,'lean':selected,'candidate':ed}))
