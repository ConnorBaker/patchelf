"""Extract the actual producer and create a separately named comparison instance."""
from pathlib import Path
import sys
old, selected, target=map(Path,sys.argv[1:])
s=selected.read_text()
a=s.index('def symbolPrefix');b=s.index('def pathNameSource');c=s.index('def pathNameRoles')
h='open Patchelf.Elf\nnamespace Patchelf.Elf.ClassView\n'
(target/'Shared.lean').write_text('import Patchelf.Elf.PathSymbolNames\n'+h+'\n'+s[a:b].rstrip()+'\nend Patchelf.Elf.ClassView\n')
(target/'Reader.lean').write_text('import Shared\n'+h+s[b:c].replace('def pathNameSource','def sharedPathNameSource')+'end Patchelf.Elf.ClassView\n')
