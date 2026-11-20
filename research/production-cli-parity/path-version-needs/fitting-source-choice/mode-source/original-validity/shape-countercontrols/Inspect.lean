import ModePublication
open Patchelf.Elf OriginalComparison.ForceCLI
def bits (src : ByteArray) : Except String String := do
  let pe ← (parse src).mapError reprStr
  let e := pe.elf
  let encoded := encode e
  let tag := (e.dynamic.getD #[]).filterMap fun d => if d.isRpathish then some d.tag.encodeU64.toNat else none
  return s!"size={src.size} encoded={encoded.size} exactEncode={encoded == src} validation={(validateElfFile e).isOk} path={repr tag} pool={e.dynstr.map (·.bytes.size)}"

def main (args : List String) : IO Unit := do
  for file in args do
    let src ← IO.FS.readBinFile file
    IO.println s!"{file}: {repr (bits src)}"
    match originalCommand src "$ORIGIN/providers" "/tmp/counter-qualifier-only" file with
    | .error err => IO.println s!"refused {err}"
    | .ok ⟨f,_⟩ =>
      let out := StoredNeeded.emit src f.plan.words
      let old ← IO.ofExcept ((parse src).mapError reprStr)
      let emitted ← IO.ofExcept ((parse out).mapError reprStr)
      let eqPool := (old.elf.dynstr.map (·.bytes)) == (emitted.elf.dynstr.map (·.bytes))
      IO.println s!"qualified {repr (bits out)} equalPool={eqPool} slots={repr (f.plan.words.map (fun w => (w.1.pos,w.1.len)))}"
