import argparse,hashlib,json,os,subprocess,sys,tempfile
from pathlib import Path
p=argparse.ArgumentParser()
for name in ('exe','section','apt','output'):p.add_argument('--'+name,type=Path,required=True)
a=p.parse_args()
def sha(path):return hashlib.sha256(path.read_bytes()).hexdigest()
def run(*args):
    return subprocess.run(args,capture_output=True)
def guest(path,kind):
    if kind=='apt':return run(path,'--version')
    if kind=='tiny':return run(sys.executable,'-c','import ctypes,sys; print(ctypes.CDLL(sys.argv[1]).probe())',str(path))
    return run(path)
def observed(r):return {'status':r.returncode,'stdout_hex':r.stdout.hex(),'stderr':r.stderr.decode(errors='backslashreplace')}
with tempfile.TemporaryDirectory() as tmp:
    root=Path(tmp)
    subprocess.run([sys.executable,Path(__file__).with_name('tiny.py').resolve()],cwd=root,check=True)
    cases=[]
    for kind,source,requests in [('section',a.section,[(m,x) for m in (False,True) for x in (b'/',b'\xff',b'@')]),
                                   ('tiny',root/'tiny.so',[(False,b'/new')]),('apt',a.apt,[(False,b'$ORIGIN/../lib'),(False,b'GLIBCXX_3.4.32')])]:
        source=source.resolve()
        for force,request in requests:
            operand=request
            if operand==b'@':
                (root/'operand').write_bytes(operand)
                operand=b'@'+os.fsencode(root/'operand')
            dest=root/str(len(cases))
            before=sha(source)
            wr=run(a.exe,*(["--force-rpath"] if force else []),"--set-rpath",operand,"--output",dest,source)
            row={'kind':kind,'mode':15 if force else 29,'request':request.hex(),'source':before,'write':observed(wr),'original_guest':observed(guest(source,kind))}
            if wr.returncode==0:
                row.update(output=sha(dest),path=observed(run(a.exe,'--print-rpath',dest)),edited_guest=observed(guest(dest,kind)))
            assert sha(source)==before
            cases.append(row)
    a.output.write_text(json.dumps({'tool':sha(a.exe),'cases':cases},indent=2)+'\n')
