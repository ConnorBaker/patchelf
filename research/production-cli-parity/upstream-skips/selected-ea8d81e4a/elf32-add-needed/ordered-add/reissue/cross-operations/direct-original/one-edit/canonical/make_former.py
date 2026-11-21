from pathlib import Path
import subprocess,sys,re
s=subprocess.check_output(['git','-C',sys.argv[1],'show','fb64950e:lean/Patchelf/CLI/Flags.lean']).decode()
out='import Patchelf.CLI.Flags\nopen Patchelf Elf StoredNeeded ClassView\nnamespace Patchelf.CLI\n'
fns=['keepDependencyRoles','checkDependencyRoles','directDependencyRewrite','checkDependencyRequest','cachedStoredAddition']
for fn in fns:
 lo=s.index('def '+fn+' (');hi=s.index('\n\n',lo)
 out+=re.sub(r'\b('+'|'.join(fns)+r')\b',r'former_\1',s[lo:hi])+'\n\n'
Path('Former.lean').write_text(out+'end Patchelf.CLI\n')
