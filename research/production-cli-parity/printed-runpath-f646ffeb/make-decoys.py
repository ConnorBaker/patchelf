"""Construct two complete copies in the elected pool and transport its section symbol."""
import argparse, importlib.util, struct
from pathlib import Path
p=argparse.ArgumentParser(description=__doc__)
for name in ['construct','sources','out']:
    p.add_argument('--'+name, type=Path, required=True)
a=p.parse_args()
spec=importlib.util.spec_from_file_location('placement',a.construct)
module=importlib.util.module_from_spec(spec)
spec.loader.exec_module(module)
a.out.mkdir()
raws={'head':b'\0tail\xfe','mid':b'/p\0tail\xff','same':b'/independent/sufficiently/long/lookup/path\0suffix'}
for source in sorted(a.sources.glob('p?m?.so')):
    original=source.read_bytes()
    for name,raw in raws.items():
        for mode in ['run','force']:
            data,geometry=module.construct(original,raw+b'\0'+raw,mode=='force')
            b=bytearray(data)
            _,_,_,ss=module.tables(data)
            original_ss=module.tables(original)[3]
            for sym in ss:
                if sym[1]!=2:continue
                for off in range(sym[4],sym[4]+sym[5],sym[9]):
                    _,info,_,idx,value,_=struct.unpack_from('<IBBHQQ',b,off)
                    if info & 15 ==3 and 0<idx<len(ss) and value==original_ss[idx][3]:
                        struct.pack_into('<Q',b,off+8,ss[idx][3])
            (a.out/(source.stem+'-raw-move-'+name+'-'+mode+'.so')).write_bytes(b)
