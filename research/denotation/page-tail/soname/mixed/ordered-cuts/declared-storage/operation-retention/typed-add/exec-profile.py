import gzip,hashlib,json,os,struct,subprocess,sys,tempfile
from pathlib import Path
here=Path(__file__).resolve().parent
def go(sdk,base,new):
 srcdata=gzip.decompress((here.parent/'contexts-c623/orig160.gz').read_bytes())
 h=lambda b:hashlib.sha256(b).hexdigest()
 with tempfile.TemporaryDirectory(prefix='added-exec-profile-') as tmp:
  p=Path(tmp);main=p/'Main.lean';main.write_text('import Patchelf.Main\n');records=[]
  for label,kind in [('dso',3),('exec',2)]:
   b=bytearray(srcdata);struct.pack_into('<H',b,16,kind);src=p/label;src.write_bytes(b);src.chmod(0o755)
   for n,q in [('previous',base),('main',new)]:
    out=p/(n+'-'+label);out.write_bytes(b'sentinel');out.chmod(0o755)
    a=[sdk/'lean','--run',main,'--add-needed','$ORIGIN/../lib/long-directory-name','--output',out,src]
    cp=subprocess.run(a,capture_output=True,env=dict(os.environ,LEAN_PATH=str(q)),timeout=50)
    r=dict(kind=label,candidate=n,source=h(b),sourceExec=subprocess.run([src]).returncode,originalWord=b[0x238],result=cp.returncode,stderr=cp.stderr.decode().replace(tmp,'$TMP').strip())
    if cp.returncode:assert out.read_bytes()==b'sentinel'
    else:
     x=out.read_bytes();o=struct.unpack_from('<Q',x,32)[0];rows=[struct.unpack_from('<IIQQQQQQ',x,o+56*i) for i in range(struct.unpack_from('<H',x,56)[0])]
     hits=[t[2]+0x400238-t[3] for t in rows if t[0]==1 and t[3]<=0x400238<t[3]+t[5]]
     r.update(sha=h(x),exec=subprocess.run([out]).returncode,word=x[hits[-1]] if hits else None)
    records.append(r)
  supplied=p/'supplied-exec'
  image=bytearray((p/'main-dso').read_bytes())
  struct.pack_into('<H',image,16,2)
  supplied.write_bytes(image)
  supplied.chmod(0o755)
  compare=p/'Compare.lean'
  compare.write_text("""import Patchelf.Elf.InitialLoadTail
open Patchelf.Elf Patchelf.Elf.ClassView
def main (args : List String) : IO Unit := do
  let src ← IO.FS.readBinFile args[0]!
  let out ← IO.FS.readBinFile args[1]!
  let goals ← IO.ofExcept (InitialLoadTail.fromImage src)
  IO.ofExcept (InitialLoadTail.retain goals (← IO.ofExcept (view out)) out)
  IO.println (repr (goals.map fun (_,s) => s.map Prod.fst))
""")
  e=dict(os.environ,LEAN_PATH=str(new))
  verify=subprocess.run([sdk/'lean','--run',compare,p/'exec',supplied],env=e,capture_output=True,text=True)
  assert verify.returncode==0, (verify.stdout,verify.stderr)
  names=subprocess.run([sdk/'lean','--run',main,'--print-needed',supplied],env=e,capture_output=True,text=True,check=True)
  result=dict(supplied=hashlib.sha256(image).hexdigest(),exec=subprocess.run([supplied]).returncode,
              roles=verify.stdout.strip(),names=names.stdout.strip())
  assert result['exec']==53 and result['names']=='$ORIGIN/../lib/long-directory-name'
  records.append(result)
  return records

def gnu(sdk, base, new, native):
    with tempfile.TemporaryDirectory(prefix='typed-add-gnu-exec-') as tmp:
        stage = Path(tmp)
        bin_dir, lib = stage/'pkg/bin', stage/'pkg/lib'
        bin_dir.mkdir(parents=True)
        lib.mkdir()
        (lib/'long-directory-name').write_bytes(gzip.decompress((here.parent/'contexts-c623/long-directory-name.gz').read_bytes()))
        main = stage/'Main.lean'
        main.write_text('import Patchelf.Main\n')
        source = stage/'app.c'
        source.write_text('#include <dlfcn.h>\n#include <stdio.h>\nint main(void) {\n    int *p = (int*)dlsym(RTLD_DEFAULT, "package_observation");\n    printf("%d\\n", p ? *p : -1);\n    return p == NULL ? 7 : *p == 917 ? 53 : 11;\n}\n')
        app = bin_dir/'gnu-exec'
        subprocess.run(['cc','-no-pie','-Wl,--build-id=none',source,'-ldl','-o',app],check=True)
        def run(args, prefix=None):
            env = dict(os.environ)
            if prefix is not None:
                env['LEAN_PATH'] = str(prefix)
            cp = subprocess.run(args, env=env, capture_output=True, text=True, timeout=60)
            return [cp.returncode, cp.stdout.strip(), cp.stderr.strip().replace(tmp, '$TMP')]
        def sha(path):
            return hashlib.sha256(path.read_bytes()).hexdigest()
        result = dict(source=sha(app), original=run([app]))
        assert result['original'] == [7,'-1','']
        for label,prefix,command in [('d111',None,[native]),('7558',base,[sdk/'lean','--run',main]),('main',new,[sdk/'lean','--run',main])]:
            dst = bin_dir/label
            call = run(command+['--add-needed','$ORIGIN/../lib/long-directory-name','--output',dst,app],prefix)
            assert call == [0,'','']
            result[label] = dict(cli=call, sha=sha(dst), process=run([dst]), validation=run([native,'validate',dst]))
            assert result[label]['process'] == [53,'917',''] and result[label]['validation']==[0,'','']
        assert result['d111']==result['7558']==result['main']
        return result

def positional(sdk, base):
    with tempfile.TemporaryDirectory(prefix='typed-add-positional-') as tmp:
        stage = Path(tmp)
        src = gzip.decompress((here.parent/'contexts-c623/orig160.gz').read_bytes())
        result = []
        for tag in [14,15]:
            b = bytearray(src)
            rows = [struct.unpack_from('<qQ',b,0x198+i*16) for i in range(9)]
            rows.remove((16,0))
            rows.insert(next(i for i,v in enumerate(rows) if v[0]==tag),(0x6ffffdfd,1))
            for i,v in enumerate(rows):
                struct.pack_into('<qQ',b,0x198+i*16,*v)
            path = stage/f'pos-{tag}'
            path.write_bytes(b)
            result.append(path)
        cmd = [sdk/'lean','--run',here/'Positional.lean',*result]
        return subprocess.check_output(cmd,env=dict(os.environ,LEAN_PATH=str(base)),text=True).strip()

if __name__=='__main__':
    sdk, old, new, native = map(lambda p:Path(p).resolve(),sys.argv[1:])
    print(json.dumps(dict(variants=go(sdk,old,new),gnu=gnu(sdk,old,new,native),positional=positional(sdk,new)),indent=2))
