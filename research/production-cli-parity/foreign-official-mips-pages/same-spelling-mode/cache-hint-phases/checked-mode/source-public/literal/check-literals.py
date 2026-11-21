"""Compare actual output-before-SET argv to the previously established two complete files."""
from pathlib import Path
import hashlib,json,os,subprocess,sys
sdk,compiled,runner,fixtures,work=map(Path,sys.argv[1:])
rows=[]
for source in ['prepared-cache','convert.new.result','stale','archived']:
 for force in [False,True]:
    dest=work/'actual-literal.out'
    dest.write_bytes(b'sentinel')
    flags=(['--force-rpath'] if force else [])+['--output',str(dest),'--set-rpath','$ORIGIN/libs',str(fixtures/source)]
    env=dict(os.environ,LEAN_PATH=str(compiled))
    r=subprocess.run([sdk/'lean',f'--load-dynlib={runner}/posix.so',f'--load-dynlib={runner}/vm-argument.so','--run',runner/'Public.lean',*flags],env=env,capture_output=True)
    good=source in ['prepared-cache','convert.new.result'] or force
    expected=((fixtures/source).read_bytes() if force and source in ['stale','archived'] else (fixtures/('prepared-cache' if force else 'convert.new.result')).read_bytes()) if good else b'sentinel'
    assert (r.returncode==0)==good and dest.read_bytes()==expected,(source,flags,r.stderr)
    rows.append(dict(source=source,force=force,exit=r.returncode,output=hashlib.sha256(expected).hexdigest(),diagnostic=r.stderr.decode().strip()))
print(json.dumps(rows,indent=2))
