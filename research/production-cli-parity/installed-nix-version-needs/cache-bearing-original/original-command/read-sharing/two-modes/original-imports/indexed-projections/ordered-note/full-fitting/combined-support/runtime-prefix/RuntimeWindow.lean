import RuntimePrefix
open Patchelf.Elf ClassView StoredNeeded
namespace SourceRuntime

def byteAgrees (body full : ByteArray) (layers : List LoadPages) (addr : Nat) : Bool :=
  match initialOffset layers body.size addr, initialOffset layers full.size addr with
  | .ok a, .ok b => ((a.bind (body[·]?)).getD 0) == ((b.bind (full[·]?)).getD 0)
  | _,_ => false

theorem byteAgrees_sound (h : byteAgrees body full layers addr = true) :
    ByteAgrees body full layers addr := by
  unfold byteAgrees at h
  cases a : initialOffset layers body.size addr with
  | error e => simp [a] at h
  | ok x =>
    cases b : initialOffset layers full.size addr with
    | error e => simp [a,b] at h
    | ok y => exact ⟨x,y,a,b,by simpa only [a,b,beq_iff_eq] using h⟩

/-- Reads only the two original inputs, their fixed elected layers, and source
    byte origins. It never reads an emitted candidate. -/
def window (body full : ByteArray) (v : View) (layers : List LoadPages) (addr n : Nat) :
    Option (PLift (Window body full v layers addr n)) := do
  if let some off := (pageOrigin layers ⟨addr,n⟩).attach then
    if bound : off.val+n ≤ body.size then
      return ⟨.affine off.val (by simpa using off.property) bound⟩
  match small : v.runtimeOrigin (some layers) body addr n,
      large : v.runtimeOrigin (some layers) full addr n with
  | .error e,.error f =>
    if h : addr+n ≤ 256^v.format.word ∧ n ≤ body.size ∧ n ≤ full.size ∧
        ∀ i : Fin n, byteAgrees body full layers (addr+i.val) = true then
      return ⟨.split e f small large h.1 h.2.1 h.2.2.1 (fun i => byteAgrees_sound (h.2.2.2 i))⟩
    else none
  | _,_ => none
end SourceRuntime
