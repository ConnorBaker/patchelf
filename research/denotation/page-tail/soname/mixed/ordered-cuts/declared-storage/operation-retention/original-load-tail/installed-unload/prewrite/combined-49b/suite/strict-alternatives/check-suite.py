from pathlib import Path
import json,hashlib,sys,subprocess as sp
root=Path(sys.argv[1])
editor=sys.argv[2]
def script(p):
 return sp.check_output(['git','-C',root,'show','e3ba641fd:lean/tests/cases/'+p.name+'.sh'],text=True)
for p in sorted(Path('first').glob('*')):
 y=p/'both';r=script(p); m={};h=hashlib.sha256(y.read_bytes()).hexdigest()
 if p.name.startswith('59'):
  exec(r.split("<<'PY'\n")[1].split('with tempfile.TemporaryDirectory')[0],m)
  obs=m['observe'](y.read_bytes()); marker=b'/nix/store/observed-path-0123456789';source=m['observe']((p/'source').read_bytes());m['runtime_note'](y.resolve(),source[1]);print('59',h,'path+note',obs==(json.loads((p/'record.json').read_text())['argv'][1].encode(),source[1]),'old occurrence',marker+b'\0' in y.read_bytes(),'wanted',bool(source[1]))
 elif p.name.startswith('60'):
  exec(r.split("<<'PY'\n")[1].split('src = bytearray')[0],m)
  print('60',h,'paths',m['names'](y.read_bytes()),'effective',sp.check_output([editor,'--print-rpath',y],text=True).strip(),'soname',sp.check_output([editor,'--print-soname',y],text=True).strip(),'flags',[(t,v) for t,v,i in m['dynamic'](y.read_bytes())[0] if t in [21,0x6ffffffb]])
 elif p.name.startswith('61'):
  prog=r.split("probe=r'''")[1].split("'''")[0];print('61',h,sp.check_output([sys.executable,'-c',prog,y.resolve()],text=True).strip())
 else: print('56',h,sp.check_output([editor,'--print-needed',y],text=True).splitlines())
