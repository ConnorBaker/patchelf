import ElfTheory.PairExtent
import ElfTheory.FirstPathPublication

open ElfTheory ElfTheory.FirstPath Editor.Header

/-- Bounds within the original-prefix-preserving table on this request. -/
example (i n : Nat) (prefixKept : 133 ≤ i) (fits : i + 5 ≤ n)
    (sizeByte : n % 256 = 133) (indexByte : i % 256 = 0) :
    256 ≤ i ∧ 389 ≤ n ∧ n ≠ i + 5 := by omega

example (i n : Nat) (prefixKept : 133 ≤ i) (fits : i + 5 ≤ n)
    (sizeByte : n % 256 = 133) : 389 ≤ n := by omega

def main (args : List String) : IO Unit := do
  let path := "/foo".toUTF8
  let name := ("/" ++ String.ofList (List.replicate 250 'u') ++ "/foo").toUTF8
  for file in args do
    let src ← IO.FS.readBinFile file
    let some (o,pool) := original? src path | throw (IO.userError "original roots")
    let some (l,r) := ElfPairExtent.padding? src o [] pool.file.len (path.size+1) | throw (IO.userError "original words")
    let lead := ByteArray.mk (Array.replicate l 0)
    let width := pool.file.len+l+path.size+1+r
    let size := width+name.size+1
    let some output := ElfPairExtent.edit? src path name | throw (IO.userError "ordinary choice")
    let mut seen := false
    for idx in [:o.root.programs.size] do
      let some pos := ExtendedLoad.start? src o.root.programs idx pool.alignment size | continue
      let some loc := ExtendedLoad.offer? src o.root.programs idx pos size | continue
      let some c := channel? o pool name loc.programs (pos+width) (loc.va+width) true lead r | continue
      let some ⟨p,_⟩ := candidate? o pool path [] idx (some c) | continue
      if p.output == output then
        unless p.certificate?.isSome do throw (IO.userError "pre-DYNAMIC-row source certificate")
        seen := true
    unless seen do throw (IO.userError "ordinary winning bytes")
    IO.println s!"{file} before={l} after={r} width={width} index={pool.file.len+l}"
