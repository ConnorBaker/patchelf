#!/bin/sh -eu
# Raw GROUP/SHNDX consumers must not silently retain shifted section indices.
cd "$(dirname "$0")/.."
: "${PATCHELF_BIN:=$(pwd)/../.lake/build/bin/patchelf}"
export PATCHELF_BIN
python3 - <<'PY'
import os,pathlib,struct,subprocess,tempfile
binary=os.path.abspath(os.environ['PATCHELF_BIN'])
def run(args):return subprocess.run([binary,*map(str,args)],capture_output=True)
def sections(data):
 h=struct.unpack_from('<16sHHIQQQIHHHHHH',data)
 rows=[struct.unpack_from('<IIQQQQIIQQ',data,h[6]+64*i) for i in range(h[12])]
 names=data[rows[h[13]][4]:rows[h[13]][4]+rows[h[13]][5]]
 return h,rows,lambda s:names[s[0]:].split(b'\0',1)[0]
with tempfile.TemporaryDirectory(prefix='patchelf-cache-indices-') as work:
 root=pathlib.Path(work); source=root/'source';cached=root/'cached'
 p=subprocess.run([os.environ.get('CC','cc'),'-x','c','-','-o',source,'-Wl,-rpath,$ORIGIN'],input=b'int main(void){return 0;}\n',capture_output=True)
 assert p.returncode==0,p.stderr
 if source.read_bytes()[:6]!=b'\x7fELF\2\1':raise SystemExit(77)
 p=run(['--build-resolution-cache','--output',cached,source]);assert p.returncode==0,p.stderr
 original=cached.read_bytes();h,rows,name=sections(original)
 note=next(i for i,s in enumerate(rows) if name(s)==b'.note.nixos.ldcache')
 owner=next(i for i,s in enumerate(rows) if name(s)==b'.comment')
 symtab=next(i for i,s in enumerate(rows) if name(s)==b'.symtab')
 checked=0
 for kind in [17,18]:
  for affected in [False,True]:
   data=bytearray(original);reference=note if affected else 1
   # GROUP word zero is flags and deliberately resembles an affected index.
   payload=struct.pack('<II',note,reference) if kind==17 else struct.pack('<I',reference)
   pos=len(data);data.extend(payload);row=list(rows[owner]);row[1]=kind;row[4]=pos;row[5]=len(payload);row[6]=symtab;row[8]=4;row[9]=4
   struct.pack_into('<IIQQQQIIQQ',data,h[6]+owner*64,*row)
   input=root/f'{kind}-{affected}.input';output=root/f'{kind}-{affected}.output';input.write_bytes(data)
   p=run(['--remove-rpath','--output',output,input])
   if affected:
    assert p.returncode!=0 and b'GROUP or extended symbol section-index transport' in p.stderr,(kind,p.returncode,p.stderr)
    assert not output.exists()
   else:
    assert p.returncode==0,(kind,p.stderr)
    out=output.read_bytes();_,after,aftername=sections(out)
    assert all(aftername(s)!=b'.note.nixos.ldcache' for s in after)
    kept=next(s for s in after if aftername(s)==b'.comment')
    assert out[kept[4]:kept[4]+kept[5]]==payload
   assert input.read_bytes()==data
   checked+=1
 print(f'PASS: {checked} affected/unaffected GROUP and SHNDX cache-removal controls')
PY
