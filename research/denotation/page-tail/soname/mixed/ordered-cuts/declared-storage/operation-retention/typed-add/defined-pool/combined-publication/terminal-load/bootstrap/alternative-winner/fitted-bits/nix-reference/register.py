from pathlib import Path
import hashlib,json,os,subprocess,sys
w,r=map(Path,sys.argv[1:3]);nix=Path('/nix/var/nix/profiles/default/bin');env=dict(os.environ,NIX_REMOTE='daemon')
cfg=next(r.rglob('mode-source/ordinary-choice/typed-first-9459/final-file/scan.nix'));target=Path(json.loads((w/'geometry.json').read_text())['last31']['old']).parent
def run(*argv):return subprocess.check_output(argv,text=True,env=env,stderr=subprocess.DEVNULL).strip()
assert not (target/'path').exists() and (target/'lib/libseccomp.so.2').is_file()
run(nix/'nix-store','--check-validity',target)
files=['plain.so','plain-stop255','plain-mask255','last31.so','last31-mask255','last31-mask8','last31-normal8','last31-upstream0','all32.so','all32-mask8','all32-normal8','all32-upstream0']
records={}
for f in files:
    src=w/f
    args=['--store','daemon','--eval-store','daemon','--option','sandbox','false','--option','substitute','false',cfg,'--argstr','elf',src]
    drv=run(nix/'nix-instantiate',*args)
    declared=run(nix/'nix-store','--store','daemon','-q','--references',drv).splitlines()
    assert str(target) in declared
    out=Path(run(nix/'nix-build','--no-out-link',*args));refs=run(nix/'nix-store','--store','daemon','-q','--references',out).splitlines()
    assert out.read_bytes()==src.read_bytes()
    found=target.name[:32].encode() in src.read_bytes()
    assert (str(target) in refs)==found
    records[f]=dict(drv=drv,output=str(out),inputRefs=declared,references=refs,sha256=hashlib.sha256(src.read_bytes()).hexdigest())
(w/'registered.json').write_text(json.dumps(records,indent=2)+'\n')
