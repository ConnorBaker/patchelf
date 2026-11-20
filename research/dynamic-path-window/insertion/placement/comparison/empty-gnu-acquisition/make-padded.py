import argparse,pathlib,hashlib,struct,json
p=argparse.ArgumentParser();p.add_argument('--source',required=True,type=pathlib.Path);p.add_argument('--out',required=True,type=pathlib.Path);a=p.parse_args();base=a.source.read_bytes();assert hashlib.sha256(base).hexdigest()=='751a888bc97111bf78c408076c2617df151f91e4c7eca129df75cc3b4687f7e4';a.out.mkdir(exist_ok=False);rows=[]
for size in [65536,524288]:
 for cause in ['first','shift','power','backing']:
  first=12 if cause=='first' else 1;shift=32 if cause=='shift' else 0;blooms=size//8-(1 if cause=='power' else 0);b=bytearray(base);b.extend(bytes(max(0,0x12000+16+blooms*8+4-len(b))));struct.pack_into('<III',b,0x12000+4,first,blooms,shift);f=a.out/(str(size)+'-'+cause+'.elf');f.write_bytes(b);rows.append(dict(case=f.stem,source_sha256=hashlib.sha256(b).hexdigest(),physical_size=len(b),declared_GNU_backing=28,first=first,bloom_words=blooms,shift=shift))
(a.out/'fixtures.json').write_text(json.dumps(rows,indent=2)+'\n')
