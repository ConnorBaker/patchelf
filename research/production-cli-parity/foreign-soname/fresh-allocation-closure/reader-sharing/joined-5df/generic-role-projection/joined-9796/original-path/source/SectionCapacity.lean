import Patchelf.Elf.Validate
open Patchelf.Elf

/-- Query the actual section nonoverlap policy on the original typed layout after
    giving its elected DYNAMIC room for one more decoded row. -/
def predict (src : ByteArray) : Except String (Nat × Bool) := do
  let parsed ← (parse src).mapError reprStr
  let e := parsed.elf
  let some i := e.dynamicIdx | throw "missing unique DYNAMIC"
  let some s := e.sections[i]? | throw "section index"
  let .dynamic ds := s.content | throw "section type"
  let expanded := {s with content := .dynamic (ds.push ⟨.null,0⟩)}
  let projected := {e with sections := e.sections.setIfInBounds i expanded}
  return (s.offset.val + expanded.encodedSize, decide projected.sectionsNonOverlapping)

def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "expected an ELF filename")
  let (last,valid) ← IO.ofExcept (predict (← IO.FS.readBinFile file))
  IO.println s!"predicted DYNAMIC exclusive end {last}; section spans disjoint {valid}"
