from pathlib import Path
import subprocess,sys
s=subprocess.check_output(['git','-C',sys.argv[1],'show','fb64950e:lean/Patchelf/CLI/Flags.lean']).decode()
out='import Patchelf.CLI.Flags\nopen Patchelf Elf StoredNeeded ClassView\nnamespace Patchelf.CLI\n'
for fn in ['directDependencyRewrite','checkDependencyRequest','cachedStoredAddition']:
 lo=s.index('def '+fn+' (');hi=s.index('\n\n',lo)
 out+=s[lo:hi].replace('def '+fn+' (','def former_'+fn+' (',1)+'\n\n'
Path('Former.lean').write_text(out+'end Patchelf.CLI\n')
