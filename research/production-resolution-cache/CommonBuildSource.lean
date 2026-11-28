import ElfTheory.CacheBuild

open Editor ElfTheory CacheBuild ResolutionNote

/-- Both package inputs have only deferred directory observations: an unexpanded $ORIGIN
    component or the absent directory embedded in the configured stock libbar.so. -/
def main (args : List String) : IO UInt32 := do
  let [input,expected] := args | return 2
  let src ← IO.FS.readBinFile input
  let some originalNames ← IO.ofExcept (names src) | return 3
  let desc ← IO.ofExcept (Editor.ResolutionSearch.resolve (m := Id) (fun _ => true) (fun _ => false) originalNames)
  let some ⟨d,acquired⟩ := (resources? src desc).attach | return 1
  match unmarked : inspect src with
  | .ok ⟨none,[]⟩ =>
    let mut elected := 0
    for grant in d.grants.attach do
      if ready : grant.val.ready src desc d.dirs.1.2 then
        have _ := publish_from_original unmarked acquired grant.property ready
        if elected == 0 then
          let actual ← IO.FS.readBinFile expected
          unless Editor.Header.emit src grant.val.writes == actual do throw (IO.userError "different published bytes")
          IO.println s!"first of {d.grants.length} original offers, body {grant.val.body.size}, offset {grant.val.pos}, {grant.val.later.length} later assignments and {grant.val.held.length} retained original ranges"
        elected := elected+1
    IO.println s!"{elected} eligible"
    return if elected>0 then 0 else 1
  | _ => return 3
