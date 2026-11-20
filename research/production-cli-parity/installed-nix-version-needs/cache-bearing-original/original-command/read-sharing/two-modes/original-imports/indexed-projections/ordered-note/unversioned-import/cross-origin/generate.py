"""Emit the side-by-side proof client using exactly the frozen functions; keep the positive replacement comparison separate."""
from pathlib import Path
import sys,re
base, edited, dst = map(Path,sys.argv[1:])
modules = [('CrossNames','crossNames'),('CrossSymbolSource','crossSymbolSource'),('CrossRole','crossRole'),('CrossRoleList','crossRoleList'),('CrossWorlds','crossWorlds'),('CrossAcquire','crossSource')]
out=['import CrossAcquire','open Patchelf.Elf ClassView StoredNeeded RuntimePathStop NameWalk','open ResolutionCache ResolutionCache.Phases','open Patchelf.Research Soname','namespace CacheRoles']
names=dict((f,f+'Fixed') for _,f in modules)
names['role_read']='role_readFixed'
def renamed(s):
    return re.sub(r'\b('+'|'.join(names)+r')\b',lambda m:names[m[0]],s)
for mod,n in modules:
    content=(edited if mod=='CrossNames' else base/(mod+'.lean')).read_text()
    if mod=='CrossRole':
        out.append(renamed(content[content.index('private theorem role_read'):content.index('/-- The retained')]))
    out.append(renamed(content[content.index('def '+n+' '):content.index('end CacheRoles')]))
out+=['end CacheRoles','#print axioms CacheRoles.crossSourceFixed']
dst.write_text('\n'.join(out)+'\n')
