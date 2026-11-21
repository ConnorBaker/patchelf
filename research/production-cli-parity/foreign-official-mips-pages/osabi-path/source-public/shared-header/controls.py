from pathlib import Path
import gzip,json,sys,subprocess,hashlib,struct,os
q,t,s=map(Path,sys.argv[1:])
j=q/'source-public/joint-main'
w=t/'observations';w.mkdir(exist_ok=True)
env=dict(os.environ,LEAN_PATH=str(t/'lib'),GROUPED_INPUTS=str(w),GROUPED_OUTPUTS=str(w/'output'))
elf=q.parent
prep={};exec((elf/'same-spelling-mode/replay.py').read_text().split('def main(t):')[0],prep)
b=bytearray(gzip.decompress((elf/'version-filename-origin/source.gz').read_bytes()));b[772:780]=bytes.fromhex('01000000cd000000');split=prep['prepare'](b,'split-order')
alias={};exec((q/'retained/fixtures.py').read_text().split('if __name__')[0],alias)
for n,data in [('split',split),('at7',alias['make'](split,7)),('at8',alias['make'](split,8))]:(w/n).write_bytes(data)
free=bytearray(gzip.decompress((elf/'mode-only/native-799efe3a/fixtures/free.elf.gz').read_bytes()))
struct.pack_into('<II',free,struct.unpack_from('<I',free,32)[0]+36*40+16,7,1)
(w/'section').write_bytes(free)
driver='import Conservative\n'+(j/'source/FileCases.lean').read_text()
driver+="""
private def identityControl : IO Unit := do
  let dir := (← IO.getEnv "GROUPED_INPUTS").getD "."
  let outDir := (← IO.getEnv "GROUPED_OUTPUTS").getD "."
  let src ← IO.FS.readBinFile (dir++"/section")
  for force in [false,true] do
    match OsAbiCheck.priorVerifiedFile src "/nonexistent".toUTF8 force 0 with
    | .error "OSABI overlaps original physical metadata" => pure ()
    | _ => throw (IO.userError "expected the old header permission refusal")
    match OsAbiCheck.verifiedFile src "/nonexistent".toUTF8 force 0 with
    | .error msg => throw (IO.userError msg)
    | .ok out => IO.FS.writeBinFile (outDir++"/identity-"++toString force) out.val
#eval identityControl
"""
(w/'Case.lean').write_text(driver)
log=subprocess.check_output([s/'lean','-DwarningAsError=true',w/'Case.lean'],env=env)
assert log==(j/'cases.log').read_bytes(),log
got={p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in (w/'output').iterdir()}
want=json.loads((j/'outputs.json').read_text())|json.loads((q/'source-public/single-permit/controls.json').read_text())['outputs']
assert got==want,(got,want)
print(log.decode().rstrip());print('matched',len(got),'complete output hashes')
