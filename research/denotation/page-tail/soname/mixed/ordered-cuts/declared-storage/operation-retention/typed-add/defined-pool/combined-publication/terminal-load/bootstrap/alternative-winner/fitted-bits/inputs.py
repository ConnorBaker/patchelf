"""Recover the exact old read and writer bodies and make scoped ELF controls."""
from pathlib import Path
import runpy,struct,subprocess
HERE=Path(__file__).resolve().parent

def sources(repo,work):
    text=(HERE.parent/'Counter.lean').read_text()
    (work/'Entry.lean').write_text(text[:text.index('def main (')])
    product=subprocess.check_output(['git','-C',repo,'show','15113183:lean/Patchelf/Elf/MappedPathSet.lean'],text=True)
    declaration=product[product.index('def versionSlotFrom ('):product.index('\ndef versionSlot (')]
    assert declaration.count('let base := tables.map')==1
    tested=declaration.replace('def versionSlotFrom (src : ByteArray)','def withRead (extra : List Span) (src : ByteArray)')
    tested=tested.replace('let base := tables.map','let base := extra ++ tables.map')
    (work/'ReadSlot.lean').write_text('import Fitted\nnamespace Patchelf.Elf.ClassView.MappedPathSet\nopen StoredNeeded\n'+tested+'\nend Patchelf.Elf.ClassView.MappedPathSet\n')

def make(work):
    file=runpy.run_path(str(HERE.parent/'replay.py'))['generate'](work)
    assert file.name=='watched'
    src=file.read_bytes()
    def variant(name, patch):
        b=bytearray(src);patch(b);(work/(name+'-src')).write_bytes(b)
    variant('object',lambda b:struct.pack_into('<HQQ',b,0xf0+48+6,4,0x400157,1))
    variant('terminator',lambda b:struct.pack_into('<HQQ',b,0xf0+48+6,4,0x400156,1))
    variant('soname',lambda b:struct.pack_into('<Q',b,0x198+8,31))
    variant('ten',lambda b:b.__setitem__(351,0))
    def first(b):
        pos=0x164+4;load=struct.unpack_from('<I',b,pos)[0]
        struct.pack_into('<I',b,pos,(load & ~(4095<<10)) | (341<<10))
    variant('first',first)
