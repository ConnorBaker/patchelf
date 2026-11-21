import Repair
import DirectWitness
open Patchelf Elf ClassView Fields
namespace Fields.Columns
private def needP (why : String) (prop : Prop) [Decidable prop] : Except String (PLift prop) :=
  if h : prop then .ok ⟨h⟩ else .error why
private def selectedE (r : Except String α) : Except String {x // r=.ok x} :=
  match r with | .ok x => .ok ⟨x,rfl⟩ | .error e => .error e
def debugSource (v : View) (p : PlacementImage) (m : Move) (es : List Assignment)
    (d : ClassView.Section) (rs : Array Row) :
    Except String ((old : Array Row) × (i : Nat) × (rel : Nat) × PLift (DebugSource v p m es d old rs i rel)) := do
  let f := p.format
  let ⟨equal⟩ ← needP "ELF class" (p.format=v.format)
  let ⟨arch⟩ ← needP "machine" (hdr p es .machine=8)
  let ⟨dyn,sd⟩ ← selectedE (v.section p.staged ".dynamic")
  let ⟨same⟩ ← needP "DYNAMIC address/extent changed" (dyn=d)
  let ⟨old,rows⟩ ← selectedE (f.rows p.staged d.file)
  let ⟨active⟩ ← needP "relative pointer absent" (old.any (fun (tag,_) => tag==0x70000035)=true)
  let ⟨i,selector⟩ ← selectedE (uniqueIndex old (fun (tag,_) => tag==0x70000035) "MIPS relative debug pointer")
  let some (_,rel) := old[i]? | throw "missing selected row"
  let ⟨val⟩ ← needP "selected debug row" (old[i]?=some (0x70000035,rel))
  let ⟨j,selectedNew⟩ ← selectedE (uniqueIndex rs (fun (tag,_) => tag==0x70000035) "MIPS relative debug pointer")
  let ⟨ordinal⟩ ← needP "debug ordinal changed" (j=i)
  let addr := referent p d i rel
  let ⟨writable⟩ ← needP "original writable referent" (v.writablePointer p.staged addr=true)
  let ⟨count⟩ ← needP "program count" ((projected v p es).segments.size=v.segments.size)
  let ⟨access⟩ ← needP "debugger memory permissions" (∀ k : Fin v.segments.size, let srcRow := v.format.field p.staged v.format.program (v.phBase k.val)
    touches f addr (progs v p es k.val)=touches v.format addr srcRow ∧
      (touches v.format addr srcRow=true → permits f addr (progs v p es k.val)=permits v.format addr srcRow))
  let ⟨word⟩ ← needP "word width" (rel<256^f.word)
  let base := d.file.pos+i*f.dynamic.size
  let cell := repairSpan f d.file i
  let ⟨fit⟩ ← needP "source debug value/location" (0<cell.len ∧ cell.pos+cell.len≤p.staged.size ∧ rel<256^cell.len)
  let ⟨digits⟩ ← needP "source debug encoding" (∀ k : Fin cell.len,
    p.staged[cell.pos+f.digit cell.len k]?=some ((rel >>> (8*k.val)).toUInt8))
  let dFrame : Decidable (Frame p m es cell) := by unfold Frame Apart; infer_instance
  let ⟨frame⟩ ← @needP "debug word overwritten" _ dFrame
  let ⟨pre⟩ ← needP "DYNAMIC beyond prefix" (cell.pos<p.cut)
  return ⟨old,i,rel,⟨⟨equal,arch,same ▸ sd,rows,active,selector,val,ordinal ▸ selectedNew,writable,count,
    access,word,show Patchelf.Research.ClassWrites.Fits f.dynamic base p.staged.size .value rel from fit,digits,frame,pre⟩⟩⟩
end Fields.Columns
