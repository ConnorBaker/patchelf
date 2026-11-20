"""Perturb only the two PT_DYNAMIC extent fields of four sorted-source DSOs."""
import argparse,struct
from pathlib import Path
p=argparse.ArgumentParser();p.add_argument("sources",type=Path);p.add_argument("out",type=Path);a=p.parse_args();a.out.mkdir()
for f in sorted(a.sources.glob("p?m?.so")):
    b=f.read_bytes()
    base=struct.unpack_from("<Q",b,32)[0]
    width,count=struct.unpack_from("<HH",b,54)
    (dynamic,)=[base+i*width for i in range(count) if struct.unpack_from("<I",b,base+i*width)[0]==2]
    for memory in (16,208):
        image=bytearray(b);struct.pack_into("<QQ",image,dynamic+32,16,memory)
        (a.out/f"{f.stem}-f16-m{memory}.so").write_bytes(image)
