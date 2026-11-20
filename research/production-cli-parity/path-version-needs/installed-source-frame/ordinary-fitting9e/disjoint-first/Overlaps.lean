import DisjointProof
open Patchelf.Elf ClassView StoredNeeded VersionSupport
private def result (src : ByteArray) (ws : Words) (s : Span) : String :=
  match licensedCell src ws >>= fun get => get s with
  | .ok _ => "allowed"
  | .error e => e
def main : IO Unit := do
  let src := ByteArray.mk #[1,2,3,4,5]
  let ws : Words := [(⟨1,2⟩,ByteArray.mk #[2,9])]
  let cases : List (String × Span × String) :=
    [("separated",⟨3,1⟩,"allowed"),("same-value-overlap",⟨1,1⟩,"allowed"),
     ("different-value-overlap",⟨2,1⟩,"unlicensed original version read"),
     ("unbacked",⟨5,1⟩,"unlicensed original version read")]
  for (label,span,expect) in cases do
    let actual := result src ws span
    unless actual == expect do throw (IO.userError (label++": "++actual))
    IO.println (label++" geometry="++toString (decide (Apart ws span))++" result="++actual)
  let conflict : Words := (⟨1,1⟩,ByteArray.mk #[6])::ws
  let value := result src conflict ⟨0,1⟩
  unless value == "incompatible source scalar writes" do throw (IO.userError value)
  IO.println ("inconsistent-assignments result="++value)
