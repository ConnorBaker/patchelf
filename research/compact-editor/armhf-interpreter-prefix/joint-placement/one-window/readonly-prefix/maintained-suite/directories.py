"""Compare the 32-bit GNU directories independently of their physical placement."""
import argparse
import json
from pathlib import Path
import struct
import subprocess


class Image:
    def __init__(self, path):
        self.path = path
        self.raw = b = path.read_bytes()
        assert b[:6] == b'\x7fELF\x01\x01'
        self.phoff, self.shoff = struct.unpack_from('<II', b, 28)
        phsize, phnum, shsize, shnum, shnames = struct.unpack_from('<5H', b, 42)
        self.ph = list(struct.iter_unpack('<8I', b[self.phoff:self.phoff+phsize*phnum]))
        section = list(struct.iter_unpack('<10I', b[self.shoff:self.shoff+shsize*shnum]))
        def data(row):
            return b[row[4]:row[4]+row[5]]
        names = data(section[shnames])
        self.sections = {names[row[0]:names.index(0,row[0])].decode():row for row in section}
        self.content = {name:data(row) for name,row in self.sections.items() if row[1]!=8}
        self.rows = list(struct.iter_unpack('<II',self.content['.dynamic']))
        self.rows = self.rows[:next(i for i,(tag,_) in enumerate(self.rows) if tag==0)]
        self.loads = [p for p in self.ph if p[0]==1]
        pool = dict(self.rows)[5]
        self.pool_mapping, = [(p[1]+pool-p[2],p[6]) for p in self.loads if p[2]<=pool<p[2]+p[4]]
        assert self.pool_mapping[0]==self.sections['.dynstr'][4]
        assert dict(self.rows)[10]==len(self.content['.dynstr'])

    def report(self, original):
        same = set(self.content)==set(original.content)
        assert same
        changed = [k for k,v in self.content.items() if v!=original.content[k]]
        operands = lambda rows:[(t,v) for t,v in rows if t not in (5,10,29)]
        assert operands(self.rows)==operands(original.rows)
        assert self.content['.dynstr'].startswith(original.content['.dynstr'])
        assert [p[6] for p in self.loads]==[p[6] for p in original.loads]
        assert self.pool_mapping[1]==original.pool_mapping[1]==5
        assert all(self.sections[k][3]==original.sections[k][3] and self.content[k]==original.content[k]
                   for k in ('.rel.dyn','.rel.plt','.gnu.version','.gnu.version_r','.dynsym','.note.ABI-tag'))
        def texts(image, flags):
            text=subprocess.check_output(['readelf',flags,image.path],text=True)
            # Remove only the two declared file-coordinate renderings, verified above
            # by an independent byte decoder. Preserve VAs, links, rows and names.
            for name in ('.rel.dyn','.rel.plt'):
                text=text.replace(f"'{name}' at offset {image.sections[name][4]:#x}",f"'{name}' at offset (file)")
            for name in ('.gnu.version','.gnu.version_r'):
                text=text.replace(f"Offset: 0x{image.sections[name][4]:08x}  Link:",'Offset: (file)  Link:')
            return text
        assert all(texts(self,f)==texts(original,f) for f in ('-rW','-VW','-nW','--dyn-syms'))
        return {'phoff':self.phoff,'shoff':self.shoff,'loads':self.loads,'changed_section_payloads':changed,
                'declared_areas':{k:self.sections[k][3:6] for k in ['.interp','.dynstr','.rel.dyn','.rel.plt','.gnu.version','.gnu.version_r']},
                'original_private_interpreter_spellings':self.raw.count(original.content['.interp'])}


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('source',type=Path)
    p.add_argument('edited',type=Path,nargs='+')
    args=p.parse_args()
    original=Image(args.source)
    print(json.dumps([Image(f).report(original) for f in [args.source,*args.edited]],indent=2))
