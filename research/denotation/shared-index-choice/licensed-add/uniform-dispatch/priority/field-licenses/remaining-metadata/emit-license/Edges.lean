import Patchelf.Elf.BootstrapPrefix
open Patchelf Elf ClassView StoredNeeded BootstrapPrefix
def main : IO Unit := do
  let src := ByteArray.mk #[0,1,2]
  let word (n : Nat) (bytes : List UInt8) : Span × ByteArray :=
    (⟨n,bytes.length⟩,⟨bytes.toArray⟩)
  for (label, writes, reads, yes) in ([
    ("empty at EOF", [word 3 []], [⟨3,0⟩], true),
    ("empty write past EOF", [word 4 []], [], false),
    ("empty read past EOF", [], [⟨4,0⟩], false),
    ("short write", [(⟨0,2⟩,⟨#[0]⟩)], [], false),
    ("equal overlap", [word 0 [0,1],word 1 [1,2]], [⟨1,2⟩], true),
    ("contradicting writes", [word 0 [0,1],word 1 [2]], [], false),
    ("changed read", [word 2 [42]], [⟨1,2⟩], false),
    ("changed outside", [word 2 [42]], [⟨0,2⟩], true)]
      : List (String × Words × List Span × Bool)) do
    let old := decide (Licensed src writes reads)
    let new := SpanLicense.licensed src writes reads
    unless old == yes && new == yes do throw (IO.userError label)
    IO.println (label, old, new)
