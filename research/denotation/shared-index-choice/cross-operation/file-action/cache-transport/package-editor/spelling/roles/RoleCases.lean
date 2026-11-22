import SpellingRoleEffect
open Patchelf Elf ClassView StoredNeeded

def main (args : List String) : IO Unit := do
  for file in args do
    let src ← IO.FS.readBinFile file
    let label := (System.FilePath.mk file).fileName.getD file
    let pair := !label.startsWith "requested-"
    let sh := "libother.so:x".toUTF8
    let rt := "libboth.so:x".toUTF8
    let pairs := (if pair then [("libboth.so".toUTF8,rt)] else []) ++ [("libother.so".toUTF8,sh)]
    let (((f,sites),_),_) ← IO.ofExcept <| (selectWith (fun s _ linked => (s,linked)) src.size).run src
    let some (site,linked) := sites.head? | throw (IO.userError "first NEEDED")
    let i := if pair then 456 else index f (site.word.bytes src)
    let ws := [(site.word,encode f site.word.len i),(⟨linked.pos+i,sh.size+1⟩,sh.push 0)]
    let some original ← IO.ofExcept (pathNameSource src) | throw (IO.userError "missing role")
    let want := NeededSpelling.wanted pairs original.meaning
    let certified := SpellingRoles.qualifyFor src ws pairs want
    let actual ← IO.ofExcept (pathNameRoles (emit src ws))
    let ok := !label.startsWith "loses-" && label != "requested-retained"
    IO.println s!"{label} index {i} {match certified with | .ok _ => "source qualified" | .error e => e}; fresh meaning {(actual == some want)}"
    unless certified.isOk == ok && (actual == some want) == ok do throw (IO.userError "unexpected result")
    if label == "strict" then
      let v := original.view
      let some j := v.segments.findIdx? (·.kind == 0x6474e551) | throw (IO.userError "missing GNU_STACK")
      let field := f.program.locate .physicalAddress (v.phBase j)
      let alternate := (field,encode f field.len ((index f (field.bytes src))+1)) :: ws
      let fresh ← IO.ofExcept (pathNameRoles (emit src alternate))
      let .error why := SpellingRoles.qualifyFor src alternate pairs want | throw (IO.userError "expected header license refusal")
      unless fresh == some want do throw (IO.userError "unexpected stack-field demand")
      IO.println s!"{label} extra GNU_STACK physical-address assignment: {why}; independently retained meanings"
