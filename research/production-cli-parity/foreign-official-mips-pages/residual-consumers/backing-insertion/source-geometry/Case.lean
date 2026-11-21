import Splice
import Forced
import Patchelf.Elf.ClassPathSlot
open Patchelf.Elf ClassView Patchelf.Research.Growth Patchelf.Research.ProductionInsertion
private def prepared (v : View) (src : ByteArray) (area : Span) (page watch : Nat) :
    Decidable (FitsGeometry v src area page (fun j => j=watch)) := by
  unfold FitsGeometry Origin.canMove Patchelf.Research.ClassWrites.Fits
  simp only [forall_eq]
  infer_instance
private def attached (x : Except ε α) : Except ε {v // x=.ok v} := match x with | .ok v => .ok ⟨v,rfl⟩ | .error e => .error e
def main (args : List String) : IO Unit := do
  let [file,reference] := args | throw (IO.userError "source and independently retained reference")
  let src ← IO.FS.readBinFile file
  let .ok ⟨v,hv⟩ := attached (view src) | throw (IO.userError "view")
  let pool ← IO.ofExcept (v.section src ".dynstr")
  let some owner := v.segments.find? (fun pg => pg.kind==1 && pg.file.pos ≤ pool.file.pos && pool.file.pos+pool.file.len ≤ pg.file.pos+pg.file.len) | throw (IO.userError "pool owner")
  let cut := owner.file.pos+owner.file.len
  let ds ← IO.ofExcept (uniqueIndex v.sections (·==pool) "pool")
  let pos := Layout.roundUp cut (max 1 (v.format.field src v.format.sectionTable (v.shBase ds) .alignment))
  let request := "/nonexistent:$ORIGIN/libs".toUTF8
  let area : Span := ⟨cut,pos+pool.file.len+request.size+1-cut⟩
  let some later := v.segments.find? (fun pg => pg.kind==1 && cut≤pg.file.pos) | throw (IO.userError "late LOAD")
  let watch := later.file.pos
  match hpre : preflight v src with
  | .error why => throw (IO.userError why)
  | .ok (old,rs) =>
    if ch : covered old rs then
      have _cert := sourceClean hpre ch
      have _public := forcedEquation (text := request) (page := 4096) hv hpre ch
      let measured ← IO.ofExcept (retainedForced v src request 4096)
      let ref ← IO.FS.readBinFile reference
      unless ref == measured do throw (IO.userError "native file differs")
      IO.println ("predicted",measured.size)
      IO.println ("cleanup",old.pos,old.len,rs.length)
    else throw (IO.userError "old path has an uncovered byte")
  let _ : Decidable _ := prepared v src area 4096 watch
  if good : FitsGeometry v src area 4096 (fun j => j=watch) then
    have _licence := makeRoom_source v src src area 4096 (fun j => j=watch) rfl good
    let (d,patched) ← IO.ofExcept (makeRoom v src src area 4096)
    unless d==advance v src area 4096 && patched[watch]?==src[watch]? do throw (IO.userError "room equation")
    IO.println (cut,area.len,watch,free v src area,alignment v src cut 4096,d,patched.size)
  else throw (IO.userError "source condition declined")
