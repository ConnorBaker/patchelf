import RecordErasure

open Editor.Header Editor.ResolutionNote RecordErasure

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected package directory")
  let dir : System.FilePath := path
  for name in ["front","back"] do
    let src ← IO.FS.readBinFile (dir / (name++".so"))
    let out ← IO.FS.readBinFile (dir / (name++"-erased.so"))
    let some (some desc) := (← IO.ofExcept (inspect src)).named | throw (IO.userError "descriptor")
    let ((_,ps),_) ← IO.ofExcept (readDirectory src)
    let ((_,after),_) ← IO.ofExcept (readDirectory out)
    let notes := ps.toList.filter (·.kind == 4)
    let final := after.toList.filter (·.kind == 4)
    let widths := if name == "front" then [4,8] else [8,4]
    unless notes.map (·.alignment) == widths && final.map (·.alignment) == widths do
      throw (IO.userError "wrong carrier order or alignment")
    for (p,q) in notes.zip final do
      let f := format src
      let b := p.file.bytes src
      let want := q.file.bytes out
      let a := p.alignment
      let some h := (partition f a b).attach | throw (IO.userError "source partition")
      if a == 4 then
        if ok : (partition f a b).isSome ∧ a &&& (a-1) = 0 ∧ 4 ≤ a ∧ (scan f b a).1 = [desc] then
          let _ := from_original ok.1 ok.2.1 ok.2.2.1 ok.2.2.2
          unless OccurrenceErase.remove f b a desc == some (some want) && want.size == 56 &&
            scan f want a == ([],56) do throw (IO.userError "certified output differs from original foreign bytes")
        else throw (IO.userError "expected source certificate")
      else unless h.val.val.length > 0 && (scan f b a).1.isEmpty && OccurrenceErase.remove f b a desc == some none &&
          want == b && b.size == 160 do throw (IO.userError "foreign carrier changed")
    IO.println s!"{name}: 4-aligned 160->56, 8-aligned 160->160; source certificate and reconstructed bytes agreed"
