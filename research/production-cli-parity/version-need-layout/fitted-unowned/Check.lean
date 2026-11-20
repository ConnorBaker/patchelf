import Patchelf.Elf.MappedPathSet
open Patchelf.Elf.ClassView

/-- This qualifier reads only the original file/plan and its finite byte license. -/
def qualify (src : ByteArray) (source : PathNameSource) (text : ByteArray) :
    Except String (PLift (∃ words reads,
      MappedPathSet.spellingPlan src source text false = .ok (words,reads) ∧
      MappedPathSet.rewriteSpelling src source text false = .ok (Patchelf.Elf.StoredNeeded.emit src words) ∧
      ∀ area ∈ reads, area.bytes (Patchelf.Elf.StoredNeeded.emit src words) = area.bytes src)) := do
  match planned : MappedPathSet.spellingPlan src source text false with
  | .error why => throw why
  | .ok (words,reads) =>
    if license : Patchelf.Elf.StoredNeeded.Licensed src words reads then
      let useful := MappedPathSet.rewriteSpelling_useful planned license
      return ⟨⟨words,reads,rfl,useful⟩⟩
    else throw "source not licensed"

def main (args : List String) : IO Unit := do
  for file in args do
    let src ← IO.FS.readBinFile file
    let some source ← IO.ofExcept (pathNameSource src) | throw <| IO.userError "no source"
    let _certificate ← IO.ofExcept (qualify src source "$ORIGIN/new".toUTF8)
    let (words,reads) ← IO.ofExcept (MappedPathSet.spellingPlan src source "$ORIGIN/new".toUTF8 false)
    if _license : Patchelf.Elf.StoredNeeded.Licensed src words reads then
      let middle ← IO.ofExcept (MappedPathSet.rewriteSpelling src source "$ORIGIN/new".toUTF8 false)
      let some fresh ← IO.ofExcept (pathNameSource middle) | throw <| IO.userError "no middle"
      let last ← IO.ofExcept (MappedPathSet.stored middle fresh 29 "$ORIGIN/new".toUTF8)
      unless middle == last do throw <| IO.userError "second stage changes bytes"
    else throw <| IO.userError "source not licensed"
    let out ← IO.ofExcept (MappedPathSet.chooseSet src (some source) "$ORIGIN/new".toUTF8 false (.error "ordinary comparator declined"))
    IO.FS.writeBinFile (file ++ ".out") out
    IO.println s!"PASS {file}, {src.size}→{out.size}"
