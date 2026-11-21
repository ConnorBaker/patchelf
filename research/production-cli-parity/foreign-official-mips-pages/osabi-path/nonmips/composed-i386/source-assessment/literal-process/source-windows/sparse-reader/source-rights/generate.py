"""Specialize the same rights proof on the unchanged product, using its audited directory program."""
from pathlib import Path
import sys
here=Path(sys.argv[1]); src=Path(sys.argv[2]); dest=Path(sys.argv[3]); sp=Path(sys.argv[4])
s=src.read_text()
q=s[s.index('structure Q ('):s.index('abbrev Words')]
tab=s[s.index('def tables (size'):s.index('def select (size')]
(dest/'CacheProgram.lean').write_text('import Patchelf.Elf.StoredNeeded\nopen Patchelf Elf ClassView StoredNeeded\nnamespace CacheProgram\n'+q+tab+'end CacheProgram\n')
exact=(sp/'Exact.lean').read_text().replace('import Baseline','import CacheProgram').replace('open Patchelf Elf ClassView StoredNeeded','open Patchelf Elf ClassView CacheProgram').replace('Baseline.','StoredNeeded.')
(dest/'ConcreteCache.lean').write_text(exact)
p=(here/'DirectoryRead.lean').read_text().replace('import Patchelf.Elf.StoredNeeded','import CacheProgram').replace('open Patchelf Elf ClassView StoredNeeded','open Patchelf Elf ClassView CacheProgram')
(dest/'DirectoryRead.lean').write_text(p)
p=(here/'SourceRights.lean').read_text().replace('import DirectoryRead','import ConcreteCache\nimport DirectoryRead').replace('open Patchelf Elf ClassView StoredNeeded I386Image','open Patchelf Elf ClassView CacheProgram I386Image')
p=p.replace('  sparse : (p.cacheReads input g).isOk=true\n','').replace('(noRuntimeCache input.size).run input=.ok','(StoredNeeded.noRuntimeCache input.size).run input=.ok').replace('(noRuntimeCache p.out.size).run p.out=.ok','(StoredNeeded.noRuntimeCache p.out.size).run p.out=.ok')
lo=p.index('    refine ⟨⟨_,first')
p=p[:lo]+'''    refine ⟨⟨_,?_⟩,⟨hs ++ ns.file :: xs.map RuntimeNoteArea.area,?_⟩⟩
    · rw [← Audit.cache_eq]; exact first
    · rw [placed_size _ _ g.install,← Audit.cache_eq]
      exact (noRuntimeCache p.size).replayWith seenQ (fun w hw => Model.window_eq g (coverage w hw))⟩
end CacheRights
#print axioms CacheRights.admit
'''
p=p.replace('refine ⟨⟨_,?_⟩','refine ⟨⟨initial ++ origNames.file :: ls.map RuntimeNoteArea.area,?_⟩')
(dest/'SourceRights.lean').write_text(p)
