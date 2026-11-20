from pathlib import Path
import sys
old,proof,live=map(Path,sys.argv[1:])
src=old.read_text()
start=src.index('def pathNameSource ');end=src.index('def pathNameRoles')
(live/'CanonicalRole.lean').write_text((proof/'Full.lean').read_text().replace('import Shared','import Patchelf.Elf.PathSymbolNames'))
pub=(proof/'Public.lean').read_text().replace('import Reader\nimport Full','import CanonicalRole')
pub=pub.replace('namespace Patchelf.Elf.ClassView\n','namespace Patchelf.Elf.ClassView\n'+src[start:end].replace('def pathNameSource','def previousPathNameSource'))
pub=pub.replace('sharedPathNameSource = pathNameSource','pathNameSource = previousPathNameSource').replace('unfold sharedPathNameSource pathNameSource','unfold pathNameSource previousPathNameSource').replace('← pathNameSource src | return none','← previousPathNameSource src | return none').replace('← sharedPathNameSource src | return none','← pathNameSource src | return none')
(live/'Canonical.lean').write_text(pub)
