import SharedAction
open Patchelf.Elf.ClassView ModeSource
private def agrees (src : ByteArray) (xs : Array (Nat × Nat)) (t : Nat) : Bool :=
  match refStrings src (xs.map (tagOnly t)),refStrings src xs with
  | .error e,.error e' => e==e'
  | .ok rs,.ok rs' => rs == setPathRefs t none rs'
  | _,_ => false
def main : IO Unit := do
  let valid : ByteArray := ⟨#[0,255,0,97,0]⟩
  let bad : ByteArray := ⟨#[0,255]⟩
  let tests : List (ByteArray × Array (Nat × Nat)) :=
    [(valid,#[]),(valid,#[(1,1),(15,3),(29,1),(29,1),(14,0)]),
     (valid,#[(15,3),(1,99)]),(valid,#[(1,99),(29,3)]),(bad,#[(29,1)]),
     (valid,#[(0x7ffffffd,999),(15,1),(14,0)]),(valid,#[(29,0)])]
  for (pool,rs) in tests do
    for t in [15,29] do
      unless agrees pool rs t do throw (IO.userError "reference effect mismatch")
    IO.println (repr (refStrings pool rs))
