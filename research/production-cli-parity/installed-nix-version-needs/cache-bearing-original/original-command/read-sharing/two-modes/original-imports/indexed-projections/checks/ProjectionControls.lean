import FrozenNames
import FrozenSpans
import LinkedVersionSpans
import CrossVersionSections
open Patchelf.Elf ClassView StoredNeeded CacheRoles
private def f : Format := ⟨true,false⟩
private def bytes (provider rev : Nat) : ByteArray := Id.run do
  let raw : ByteArray := ⟨#[1,0,1,0,1,0,0,0,16,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0]⟩
  let raw := (raw ++ ⟨Array.replicate 192 0⟩).set! 0 rev.toUInt8 |>.set! 4 provider.toUInt8
  return (f.put raw f.sectionTable (33+64) .info 1).toOption.getD raw
private def root (link : Nat) : ClassView.Section := ⟨0,0x6ffffffe,⟨0,32⟩,0,link⟩
private def pool (kind:=3) (len:=1) : ClassView.Section := ⟨0,kind,⟨32,len⟩,0,0⟩
private def v (ss : Array ClassView.Section) : View := ⟨f,3,0,⟨0,0⟩,⟨0,0⟩,⟨33,192⟩,ss,#[]⟩
def originalSections (b : ByteArray) (v : View) : Except String (List (List PathVersionNeeds.Demand)) := do
  let _ ← FrozenRoots.keepSourceSections b [] v v (by simp [Licensed])
  PathVersionNeeds.sections b v
def carriedSections (b : ByteArray) (v : View) : Except String (List (List PathVersionNeeds.Demand)) := do
  let reading ← CacheRoles.sectionResult b [] v v (by simp [Licensed])
  reading.val
private def status (r : Except String α) := match r with | .ok _ => "ok" | .error why => why
private def cases : List (String × ByteArray × View) := [
  ("missing-before-bad-provider",bytes 1 1,v #[root 255,root 2,pool]),
  ("missing-before-bad-aux",bytes 0 0,v #[root 255,root 2,pool]),
  ("missing-before-good",bytes 0 1,v #[root 255,root 2,pool]),
  ("count-zero",bytes 1 1,v #[root 1,pool]),
  ("count-zero-missing",bytes 1 1,v #[root 255,pool]),
  ("count-zero-wrong-kind",bytes 1 1,v #[root 1,pool 1]),
  ("count-zero-pool-outside",bytes 1 1,v #[root 1,pool 3 194]),
  ("one-parent-success",bytes 0 1,v #[pool,root 2,pool])]
#eval cases.map fun (name,b,view) => (name,reprStr (originalSections b view) == reprStr (carriedSections b view),status (carriedSections b view))
def main : IO Unit := do
  for (name,b,view) in cases do
    let previous := originalSections b view
    let current := carriedSections b view
    let before := FrozenFit.linkedVersionSpans b [] view (by simp [Licensed])
    let after := CacheFitImage.linkedVersionSpans b [] view (by simp [Licensed])
    unless reprStr previous == reprStr current && reprStr (before.map Subtype.val) == reprStr (after.map Subtype.val) do
      throw (IO.userError ("comparison failed: "++name))
    IO.println s!"{name} | demands={status current} | spans={status after}"
  let b := bytes 0 1
  let left := v #[pool,root 2,pool]
  let right := v #[pool,root 2,{pool with file := ⟨33,1⟩}]
  let d₁ ← IO.ofExcept (carriedSections b left)
  let d₂ ← IO.ofExcept (carriedSections b right)
  let windows := fun (v : View) => (CacheFitImage.linkedVersionSpans b [] v (by simp [Licensed])).map Subtype.val
  let x ← IO.ofExcept (windows left)
  let y ← IO.ofExcept (windows right)
  unless d₁ == d₂ && reprStr x != reprStr y do throw (IO.userError "expected same demands and distinct physical spans")
  IO.println s!"separate linked pool: equal ordered demands; {reprStr x} vs {reprStr y}"
