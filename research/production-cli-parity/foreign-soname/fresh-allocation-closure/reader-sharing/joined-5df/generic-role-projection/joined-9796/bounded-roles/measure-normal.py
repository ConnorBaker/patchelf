from pathlib import Path
import argparse,json,subprocess,os,hashlib
p=argparse.ArgumentParser()
for s in ['cases','baseline','candidate','sdk','imports','out']:p.add_argument('--'+s,required=True,type=lambda x:Path(x).resolve())
a=p.parse_args();a.out.mkdir()
h=lambda f:hashlib.sha256(f.read_bytes()).hexdigest();src=a.out/'Run.lean';src.write_text('''import Patchelf.Elf.ClassPathSlot
open Patchelf.Elf.ClassView
def main (args : List String) : IO Unit := do
  let [file,text,out] := args | throw (IO.userError "file text out")
  let bytes ← IO.FS.readBinFile file
  let v ← IO.ofExcept (view bytes)
  let stored ← IO.ofExcept (StoredRunpath.set v bytes text.toUTF8)
  let ordinary ← IO.ofExcept (setClassPath bytes text.toUTF8 false none 4096 false)
  unless stored == ordinary do throw (IO.userError "stored output differs from class setter output")
  IO.FS.writeBinFile out stored
''')
result={}
for name,case in json.loads((a.cases/'inputs.json').read_text()).items():
 f=a.cases/name/'source';dest=a.out/name;dest.mkdir();assert h(f)==case['sha']
 row=dict(case);result[name]=row
 for label,cmd in [('old',[a.baseline,'--set-rpath',case['request'],'--output',dest/'old',f]),('new',[a.candidate,'--set-rpath',case['request'],'--output',dest/'new',f]),('stored',[a.sdk/'bin/lean','--run',src,f,case['request'],dest/'stored'])]:
  out=dest/label;out.write_bytes(b'sentinel');q=subprocess.run(cmd,capture_output=True,text=True,env=os.environ|{'LEAN_PATH':str(a.imports)})
  row[label]={'sha':h(out),'rc':q.returncode,'diagnostic':q.stderr}
 assert h(f)==case['sha']
(a.out/'report.json').write_text(json.dumps(result,indent=2)+'\n')
