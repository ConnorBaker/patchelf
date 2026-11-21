"""Compile the proposed delta against the frozen product and replay exact original files."""
import hashlib,json,os,subprocess,sys,tempfile
from pathlib import Path

here=Path(__file__).resolve().parent
repo=Path(subprocess.check_output(['git','-C',here,'rev-parse','--show-toplevel'],text=True).strip())
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
def blob(rev,path): return subprocess.check_output(['git','-C',repo,'show',rev+':'+path],text=True)
product='912e9c71f720acba80fd6ded84fa51b76ca7d18b'
retag='63d4bc04c77dbd740b425044ab1554aad0472910'
def changed(w,name,text):
 original=w/name
 original.write_text(text)
 return subprocess.check_output(['patch','-s','-o','-','-i',here/(name+'.patch'),original],cwd=w,text=True)
def build(sdk,lower,w):
 env=dict(os.environ,SDK=str(sdk.parent),PATH=str(sdk)+os.pathsep+os.environ['PATH'],LEAN_PATH=str(w)+os.pathsep+str(lower))
 def run(cmd): return subprocess.run(cmd,cwd=w,env=env,text=True,capture_output=True,check=True).stdout
 run([here.parent/'build.sh',w])
 original=blob(product,'lean/Patchelf/Elf/GrowEOF.lean')
 revised=changed(w,'GrowEOF.lean',original)
 # The two spellings avoid redeclaring a lower's public constant in a leaf.
 new=revised[revised.index('theorem ElfFile.valid_dynamicRows'):revised.index('theorem ElfFile.valid_mapDynamic (')]
 (w/'Core.lean').write_text('import Patchelf.Elf.GrowEOF\nnamespace Patchelf.Elf\nopen Layout\n'+new.replace('valid_mapDynamicReads','valid_mapDynamicReads_compat')+'\nend Patchelf.Elf\n')
 (w/'Joined.lean').write_text(changed(w,'FromFile.lean',blob(retag,'research/lean-api-audits/ordered-edit-observation/retag/FromFile.lean')))
 shape='research/production-cli-parity/path-version-needs/fitting-source-choice/mode-source/public/joined-f8-bound-slot/shared-shape/source/ShapeUpdate.lean'
 (w/'ShapeUpdate.lean').write_text(blob(retag,shape))
 support=blob(product,'lean/Patchelf/Elf/ByteRoundtrip.lean')
 (w/'RoundtripSupport.lean').write_text('import Patchelf.CLI.Flags\nnamespace Patchelf.Elf\nopen Layout\n'+support[support.index('theorem decodeDynamicLoop_congr'):support.index('/-! ## .dynamic section discharge')]+'end Patchelf.Elf\n')
 frame=blob(retag,'research/production-cli-parity/path-insertion/validation/DecodedFrame.lean')
 (w/'DecodedFrame.lean').write_text(frame.replace('import Patchelf.Elf.ByteRoundtrip','import RoundtripSupport'))
 for f in ['Transport','Wire','Controls']: (w/(f+'.lean')).write_bytes((here/(f+'.lean')).read_bytes())
 imports={}
 for mod in ['Core','ShapeUpdate','RoundtripSupport','DecodedFrame','Transport','Wire','Joined']:
  leaf=w/(mod+'.lean')
  msg=run(['lean','-DwarningAsError=true','-o',mod+'.olean',leaf.name])
  if msg: print(msg.strip())
  paths=run(['lean','--deps',leaf.name]).splitlines()
  imports[mod]={'source':sha(leaf),'imports':{Path(p).name:sha(Path(p)) for p in paths}}
 run(['leanchecker','Joined'])
 assert imports==json.loads((here/'bindings.json').read_text())
 return run

if __name__ == '__main__':
 if len(sys.argv) not in (4,6):
  raise SystemExit('usage: replay.py SDK_BIN PRODUCT_PREFIX FIXTURES [NIX_BASH UPSTREAM_EXECUTABLE]')
 sdk,lower,fixtures=map(lambda q:Path(q).resolve(),sys.argv[1:4])
 with tempfile.TemporaryDirectory(prefix='retag-validator-') as d:
  w=Path(d)
  try:
   run=build(sdk,lower,w)
   record=json.loads(run([sys.executable,here/'controls.py',w,fixtures]))
   assert record == json.loads((here/'results.json').read_text())
   if len(sys.argv)==6:
    observed=run([sys.executable,here/'nix_bash.py',*sys.argv[4:]])
    assert json.loads(observed)==json.loads((here/'nix-bash.json').read_text())
  except subprocess.CalledProcessError as e:
   print(e.stdout,e.stderr,file=sys.stderr)
   raise
