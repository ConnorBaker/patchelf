"""Read the original and final selected string pool and execute the enrolled object."""
from pathlib import Path
import runpy
import sys
from elftools.elf.elffile import ELFFile

ROOT=next(p for p in Path(__file__).resolve().parents if (p/'editor/proofs/Slot.lean').is_file())
fit=runpy.run_path(str(ROOT/'research/compact-editor/shared-path-inventory/fitting-private/acquisition/publication/query-locality/package.py'))['fit']


def observe(path):
    with path.open('rb') as f:
        elf=ELFFile(f)
        pool=elf.get_section_by_name('.dynstr')
        path_tag,=[t for t in elf.get_section_by_name('.dynamic').iter_tags() if t.entry.d_tag=='DT_RUNPATH']
        return (pool['sh_offset'],pool['sh_size'],path_tag.entry.d_val,path_tag.runpath,fit.guest(path))


def check(root):
    for label,expected,target in [('bound',36,'$ORIGIN/new'),('subscribed',111,'$ORIGIN/new'),
                                  ('equal-byte',111,'$ORIGIN/other'),('suffix',36,'$ORIGIN')]:
        orig=observe((root/(label+'.so')).resolve())
        final=observe((root/(label+'.actual')).resolve())
        assert orig[3:] == ('$ORIGIN/original-long-provider',(17,expected))
        assert final[3:] == (target,(29,expected))
        assert (orig[:3]!=final[:3]) == (label=='subscribed')
        print(label,orig,'→',final)


if __name__=='__main__':
    check(Path(sys.argv[1]))
