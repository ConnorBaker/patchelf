import Consumer
import OutputFrame
import Patchelf.Elf.NeededSpelling
import PathPhase
open Patchelf Elf ClassView StoredNeeded MappedRequirements NeededReplacement
def main (files : List String) : IO Unit := do
  let [source,realized] := files | throw (IO.userError "source and realized file required")
  let b ← IO.FS.readBinFile source
  let out ← IO.FS.readBinFile realized
  let old := "libchoice.so".toUTF8
  let newName := "VER_2".toUTF8
  let text := "$ORIGIN/a".toUTF8
  let ps := [(old,newName)]
  let s ← IO.ofExcept (Mixed.sourceAction b old newName (some (29,text)))
  let _ ← IO.ofExcept (Mixed.sameRunpath b text)
  let some t ← IO.ofExcept (elect out) | throw (IO.userError "no target roles")
  let ws ← IO.ofExcept (occurrencePlan b ps s.val)
  let _ ← IO.ofExcept (Mixed.resources b ws)
  unless emit b ws == out do throw (IO.userError "source occurrence schedule differs")
  IO.println s!"licensed occurrence plan {ws.length} assignments; cache and OS payload resources certified"
  let expected ← IO.ofExcept (foreignReplaceWithSpelling b ps 4096)
  unless expected == out do throw (IO.userError "replacement winner differs")
  IO.ofExcept (checkElected (some s.val) out ps)
  IO.ofExcept (checkPathStringRoles b out (some (29,text)) ps)
  IO.println s!"same-text source roles {s.val.names.length}; replacement winner equals published bytes"
  unless !(Mixed.sourceAction b old newName (some (29,"$ORIGIN/b".toUTF8))).isOk do
    throw (IO.userError "different search path unexpectedly qualified")
  for r in [:s.val.roles.length] do
    let some oldB := Mixed.atOrdinal s.val [] r 1 | throw (IO.userError "no original slot")
    let some next := Mixed.atOrdinal t [] r 1 | throw (IO.userError "no replacement slot")
    let .imported x := oldB | throw (IO.userError "original not imported")
    let .imported y := next | throw (IO.userError "replacement not imported")
    unless x.provider == old && y.provider == newName && (x.names == y.names) &&
      (x.hash == y.hash) && x.hidden == y.hidden do throw (IO.userError "binding differs")
    IO.println s!"role {r} ordinal 1: {String.fromUTF8! x.provider}/{String.fromUTF8! x.names.1} -> {String.fromUTF8! y.provider}/{String.fromUTF8! y.names.1} hash {y.hash}, auxiliary hidden {y.hidden}"
