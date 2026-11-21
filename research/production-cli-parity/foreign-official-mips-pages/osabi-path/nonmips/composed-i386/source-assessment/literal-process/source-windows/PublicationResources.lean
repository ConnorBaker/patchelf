import SourcePayload
import StageModel
open Patchelf Elf ClassView StoredNeeded I386Image
namespace I386Image.Model
structure Publication (input : ByteArray) (p : Model) (code : UInt8) : Prop where
  cache : (∃ rs, (noRuntimeCache input.size).run input=.ok ((),rs)) ∧
    ∃ ts, (noRuntimeCache p.out.size).run p.out=.ok ((),ts)
  os : ∃ a b, osPathPayloads input=.ok a ∧ osPathPayloads p.out=.ok b ∧ (a==b)=true
  abi : p.out[7]?=some code

def publication (input : ByteArray) (p : Model) (frame : p.Frame) (code : UInt8) :
    Except String (PLift (Publication input p code)) := do
  let ⟨((),rs),old⟩ ← getRead ((noRuntimeCache input.size).run input)
  let ⟨fresh⟩ ← p.cacheReads input frame
  let ⟨payload⟩ ← p.osReads input frame
  let ⟨byte⟩ ← demand ((p.datum 8)[7]?=some code) "assigned OSABI byte differs from request"
  return ⟨⟨⟨⟨rs,old⟩,fresh⟩,payload,(abi frame).trans byte⟩⟩
end I386Image.Model
#print axioms I386Image.Model.publication

def PoolAppend.Prepared.publication (input : ByteArray) (o : PoolAppend.Source staged text)
    (q : PoolAppend.Prepared o tag page) (sample : PoolAppend.Sample (q.stage.model o) (rows:=q.rows o)) (code : UInt8) :
    Except String (PLift ((q.stage.model o).Publication input code)) :=
  (q.stage.model o).publication input sample.frame code
