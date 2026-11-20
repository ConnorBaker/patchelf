import argparse,hashlib,json,os,shutil,struct,subprocess
from pathlib import Path
def execute(xs): return subprocess.run(list(map(str,xs)),capture_output=True,timeout=15)
def run(a):
 out=a.work.resolve();out.mkdir(exist_ok=False)
 for lib in ['a','b']: shutil.copytree(a.fixtures/lib,out/lib)
 cases={}
 for code in ['aa','ab','ba','bb']:
  src=out/code;shutil.copyfile(a.fixtures/code,src);src.chmod(0o755)
  old=src.read_bytes()
  for target in 'ab':
   product=out/f'{code}-{target}';product.write_bytes(b'sentinel');product.chmod(0o755)
   text='$ORIGIN/'+target
   cmd=lambda f,d,t:execute([a.cli,'--set-rpath','$ORIGIN/'+t,'--output',d,f])
   p=cmd(src,product,target); result={'exit':p.returncode,'message':p.stderr.decode().strip()}
   if p.returncode:
    assert product.read_bytes()==b'sentinel'
   else:
    data=product.read_bytes(); dynsym=execute(['readelf','--syms','--wide',product]).stdout.decode()
    guest=execute([a.qemu,'-L',a.sysroot,product])
    query=execute([a.cli,'--print-rpath',product])
    twice=out/(product.name+'-again'); again=cmd(product,twice,target)
    switched=out/(product.name+'-switch'); opposite='b' if target=='a' else 'a'
    other=cmd(product,switched,opposite)
    again_source=out/(product.name+'-back')
    back=cmd(switched,again_source,target) if not other.returncode else None
    result.update(sha256=hashlib.sha256(data).hexdigest(),raw_reads=[struct.unpack_from('<I',data,i)[0] for i in [0x3f60,0x6f60]],
                  print=query.stdout.decode().strip(),guest=guest.returncode,
                  changes=[i for i,(x,y) in enumerate(zip(old,data)) if x!=y],same_size=len(old)==len(data),
                  symbol7=[x.strip() for x in dynsym.splitlines() if x.strip().startswith('7:')],
                  reissue=again.returncode==0 and data==twice.read_bytes(),
                  toggle_exit=other.returncode,toggle_guest=execute([a.qemu,'-L',a.sysroot,switched]).returncode if not other.returncode else None,
                  back_equal=back is not None and back.returncode==0 and again_source.read_bytes()==data)
   assert src.read_bytes()==old
   cases[code+'-'+target]=result
 return {'binary':hashlib.sha256(a.cli.read_bytes()).hexdigest(),'cases':cases}
if __name__=='__main__':
 ap=argparse.ArgumentParser()
 for key in ['cli','fixtures','work','qemu','sysroot']: ap.add_argument('--'+key,type=Path,required=True)
 print(json.dumps(run(ap.parse_args()),indent=2,sort_keys=True))
