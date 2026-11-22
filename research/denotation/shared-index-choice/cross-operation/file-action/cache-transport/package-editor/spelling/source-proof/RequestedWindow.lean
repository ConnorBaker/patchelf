import Patchelf.CLI.Flags
open Patchelf Elf ClassView StoredNeeded NeededSpelling CLI

def main (args : List String) : IO Unit := do
  let [source,dest,setting,revision] := args | throw (IO.userError "original proposed retained|independent")
  let src ← IO.FS.readBinFile source
  let dst ← IO.FS.readBinFile dest
  let .files a ← parseFlagArgs ["--replace-needed","libother.so","libother.so:x","--output",dest,source] {} |
    throw (IO.userError "args")
  let opts : Options := {outputPath := some dest}
  let ids := [(25,47),(25,50)]
  let pe ← ordinaryPathInput a src
  let objects ← IO.ofExcept (packageObjectReads src ids)
  let some r ← IO.ofExcept (NeededReplacement.request src pe.elf a.replacements) | throw (IO.userError "no request")
  let some sourceRoles ← IO.ofExcept (pathNameSource src) | throw (IO.userError "no path roles")
  let expected := wanted a.replacements sourceRoles.meaning
  match offers src a.replacements objects.frame with
  | .error why =>
    unless setting == "duplicate" && why == "requires one changed dependency operand" do throw (IO.userError why)
    let (deps,_) ← IO.ofExcept (interpret src)
    let changed := deps.filter (fun old => action a.replacements old != old)
    unless changed.length == 2 do throw (IO.userError "two useful requests")
    IO.println "duplicate requested operands 2"
  | .ok offer =>
    let i := StoredNeeded.index offer.format (offer.site.word.bytes src)
    let some old := offer.site.linked.lookup i | throw (IO.userError "missing old spelling")
    let requested : Span := ⟨offer.linked.pos+i,old.size+1⟩
    let aliases := offer.reads.count requested
    let original := setting == "independent" && revision == "v2"
    let allowed := if revision == "v1" then {offer with reads := offer.reads.erase requested} else offer
    unless i == 200 && offer.permits src i == original && allowed.permits src i == (setting == "independent") do
      throw (IO.userError "selected-window discrimination")
    IO.println s!"{setting} references {aliases}, source permit {offer.permits src i}, skipping only requested occurrence {allowed.permits src i}"
  let ready ← IO.ofExcept (pathBytes a opts src dst)
  unless ready.1 == dst do throw (IO.userError "publication changed the proposal")
  IO.ofExcept ((validateBytes dst).mapError (·.message))
  IO.ofExcept (r.check dst)
  discard <| IO.ofExcept ((noRuntimeCache dst.size).run dst)
  discard <| IO.ofExcept (objects.reopen src dst ids)
  let paths ← IO.ofExcept (pathNameRoles dst)
  unless ((paths == some expected) == (setting != "retained")) do throw (IO.userError "fresh path roles")
  IO.println s!"fresh requested and retained string readings agree {paths == some expected}"
