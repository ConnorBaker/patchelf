from pathlib import Path
import sys,os,re,subprocess
d=Path(sys.argv[1]);sdk=Path(os.environ['PROOF_SDK']);files=['Ops/NoDefaultLib','Ops/AddDebugTag']
syms=[s for f in files for s in re.findall(r'^theorem (\w+)',(d/('base/Patchelf/Elf/'+f+'.lean')).read_text(),re.M)]
p=d/'Signatures.lean';p.write_text('import Patchelf.CLI.Flags\nopen Patchelf.Elf\n'+'\n'.join('#check '+s for s in syms)+'\n')
r=[subprocess.check_output([sdk/'lean',p],env=dict(os.environ,LEAN_PATH=str(d/v))) for v in ['base','new']];assert r[0]==r[1];(d/'signatures.txt').write_bytes(r[0]);print(len(syms))
