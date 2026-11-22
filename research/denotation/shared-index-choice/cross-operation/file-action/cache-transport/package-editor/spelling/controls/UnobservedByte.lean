import Patchelf.CLI.Flags
open Patchelf Elf ClassView CLI NeededSpelling StoredNeeded
def main (args : List String) : IO Unit := do
  let [source,dest] := args | throw (IO.userError "source output")
  let src ← IO.FS.readBinFile source
  let dst ← IO.FS.readBinFile dest
  let .files a ← parseFlagArgs ["--replace-needed","libboth.so","libboth.so:x",
      "--replace-needed","libother.so","libother.so:x","--output",dest,source] {} | throw (IO.userError "args")
  let opts : Options := {outputPath := some dest}
  let pe ← ordinaryPathInput a src
  let ids := [(25,47),(25,50)]
  let old ← IO.ofExcept (packageObjectReads src ids)
  let some r ← IO.ofExcept (NeededReplacement.request src pe.elf a.replacements) | throw (IO.userError "no request")
  let o ← IO.ofExcept (offers src r.options old.frame)
  let i := 456
  let ws := o.writes i
  unless decide (Licensed src ws (o.protected i)) do throw (IO.userError "unlicensed")
  unless !o.permits src i && o.site.runtime.lookup i == some o.names.1 && dst == emit src ws do
    throw (IO.userError "proposal differs")
  let ready ← IO.ofExcept (pathBytes a opts src dst)
  unless ready.1 == dst do throw (IO.userError "published proposal differs")
  IO.ofExcept ((validateBytes dst).mapError (·.message))
  IO.ofExcept (r.check dst)
  discard <| IO.ofExcept ((noRuntimeCache dst.size).run dst)
  discard <| IO.ofExcept (old.reopen src dst ids)
  unless (← IO.ofExcept (pathNameRoles dst)) == some o.meaning do throw (IO.userError "live readings differ")
  IO.println "licensed words and objects, paths, dependencies, versions, validity, cache and published bytes agree; original-byte policy rejects"
