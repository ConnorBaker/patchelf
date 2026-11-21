import ArgSyntax
open Patchelf Elf ClassView
namespace I386Process
abbrev Refs := Array (Nat × ByteArray)
def paths (old : Refs) := old.filter (fun (k,_) => pathTag k)
def retained (old : Refs) := old.filter (fun (k,_) => !pathTag k)
def wanted (old : Refs) (tag : Nat) (text : ByteArray) : Refs :=
  if text.isEmpty && (paths old).isEmpty then #[]
  else #[(tag,(StringTable.findNullFrom text 0 0).getD text)]

/-- Per-role equations, after independently electing the two role lists. -/
theorem roleRequest {before after : List Refs} (len : before.length = after.length)
    (each : ∀ pair ∈ before.zip after, retained pair.2 = retained pair.1 ∧
      paths pair.2 = wanted pair.1 tag text) :
    checkPathRoleRequest before after (some (tag,text)) [] = .ok () := by
  letI : LawfulBEq ByteArray := byteArrayLawfulBEq
  unfold checkPathRoleRequest
  have : ∀ old : Refs, ((retained old).map (fun (k,n) => (k, if k == 1 then
      (([] : List (ByteArray × ByteArray)).reverse.lookup n).getD n else n))) = retained old := by
    intro old
    simp
  apply (show ∀ {b : Bool}, b = true → need b _ = .ok () from fun {_} h => by simp [need,h,pure,Except.pure])
  rw [Bool.and_eq_true]
  refine ⟨by simp [len],List.all_eq_true.mpr ?_⟩
  rintro ⟨a,b⟩ hp
  obtain ⟨keep,set⟩ := each (a,b) hp
  change (retained b == _ && paths b == wanted a tag text) = true
  rw [keep,set]; change (retained a == _ && wanted a tag text == wanted a tag text) = true
  simp [retained]

end I386Process
