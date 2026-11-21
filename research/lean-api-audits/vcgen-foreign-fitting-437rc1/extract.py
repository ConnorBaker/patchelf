from pathlib import Path
import subprocess,sys
repo, out = Path(sys.argv[1]).resolve(),Path(sys.argv[2])
def read(file):
    return subprocess.check_output(['git','-C',repo,'show','b61dc956d23b8caf5b8bed53e8d147a956021fec:lean/Patchelf/'+file+'.lean'],text=True)
def take(s,n):
    return 'def '+n+' '+s.split('\ndef '+n+' ',1)[1].split('\n\n',1)[0]+'\n'
flags,needed=read('CLI/Flags'),read('Elf/NeededReplacement')
body=take(needed,'foreignWith')
(out/'Selected.lean').write_text('import ABI\nopen StoredNeeded (Observation)\nnoncomputable section\n'+''.join(take(flags,n) for n in ['cachePublication','cacheRemovalPublication','publishPathOrNeeded'])+body)
start=body.index('    let fitting := do\n')
end=body.index('    match fitting with',start)
rhs=body[start+len('    let fitting := do\n'):end]
(out/'Fitting.lean').write_text('''import Selected
open StoredNeeded (Observation)
noncomputable section
def fitting (src : ByteArray) (pairs : List StoredNeeded.Names) (page : Nat)
    (role : MappedRequirements.Source) (source : Option MappedRequirements.Source)
    (reason : String) (wanted : Observation) : Except String ByteArray := do
'''+ '\n'.join(line[4:] for line in rhs.splitlines())+'\n')
