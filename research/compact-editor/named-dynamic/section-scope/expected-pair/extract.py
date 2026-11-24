"""Extract both actual strict-writer bodies and compare them through their two differing inputs."""
from pathlib import Path
from hashlib import sha256
import sys
joined, strict, dest = (Path(x) for x in sys.argv[1:])

assert sha256(joined.read_bytes()).hexdigest() == '69c113c2c9f8a54d51dac9b53c44cc7a35050d77700777b7cd2464d7a6182c94'
assert sha256(strict.read_bytes()).hexdigest() == '782f24312d9e3f4a944009242862996c77e857c888b288ebe24583cce1d32252'
def implement(src):
    return src[src.index('def realize ('):src.index('def edit (')].strip()
def retire(body,name,params):
    body=body.replace('def realize (src','def '+name+' (ret : RetireReader) '+params+' (eff : ret = chosenRet) (src',1)
    source='let ⟨clean,hClean⟩ ← witness (pathRetirement v src rs.2 refs request keepPool)'
    assert body.count(source)==1
    return body.replace(source,'''let ⟨clean,hw⟩ ← witness (ret src ⟨v,hv⟩ rs.2 refs request keepPool)
  have hClean : pathRetirement v src rs.2 refs request keepPool = .ok clean :=
    (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun eff src) ⟨v,hv⟩) rs.2) refs) request) keepPool).symm.trans hw''')
s=joined.read_text()
orig=strict.read_text()
prem='''namespace Editor.Dynamic
open Header (Area Writes Entry emit)
abbrev Rooted (b : ByteArray) := {v : Image // image b = .ok v}
abbrev RetireReader := (b : ByteArray) → Rooted b → List Area → List Reference → Request → Bool → E Writes
abbrev OwnerReader := (b : ByteArray) → Rooted b → E (Entry × Entry)
def chosenRet : RetireReader := fun b v => pathRetirement v.val b
def chosenOwners : OwnerReader := fun b v => do namedPair (← Section.inSections b v.val.ss)
'''
old=retire(implement(orig),'previousCore','(getEntry : ByteArray → ByteArray → E Entry)').replace('Section.namedEntry out','getEntry out')
new=retire(implement(s),'factoring','(owners : OwnerReader)').replace('let (dynamic,strings) ← namedPair (← Section.inSections out fresh.ss)','let (dynamic,strings) ← owners out ⟨fresh,hf⟩')
assert old.count('getEntry out')==2 and new.count('owners out ⟨fresh,hf⟩')==1
laws='''
theorem factored (ret : RetireReader) (owners : OwnerReader) (hr : ret = chosenRet)
    (ho : owners = chosenOwners) (src req page keep) :
    factoring ret owners hr src req page keep = realize src req page keep := by
  subst ret
  subst owners
  simp only [factoring,realize,chosenOwners,chosenRet,bind_assoc]

def entryPair (getEntry : ByteArray → ByteArray → E Entry) : OwnerReader := fun b _ => do
  return (← getEntry b ".dynamic".toUTF8, ← getEntry b ".dynstr".toUTF8)

theorem previousFactored (ret : RetireReader) (getEntry) (hr : ret = chosenRet)
    (src req page keep) :
    previousCore ret getEntry hr src req page keep = factoring ret (entryPair getEntry) hr src req page keep := by
  simp only [previousCore,factoring,entryPair,bind_assoc,pure_bind]

end Editor.Dynamic
'''
dest.write_text(s+'\n'+prem+new+'\n'+old+'\n'+laws)
