import Planner
import Original
open Patchelf Elf ClassView StoredNeeded StoredSuffix

#eval show IO Unit from do
  let src ← IO.FS.readBinFile "/nix/store/902qbyjwb8saym3b589njx7nsqifaajc-patchelf-stored-libz-package/libz.so.1"
  let text := "$ORIGIN/new".toUTF8
  let some roles ← IO.ofExcept (pathNameSource src) | throw (IO.userError "roles")
  let p ← IO.ofExcept (MappedPathSet.prepare src roles 29 true false)
  let some head := p.sites[0]? | throw (IO.userError "slot")
  let old := head.old
  let some longer := head.pool.lookup old | throw (IO.userError "old")
  let lead := longer.extract 0 (longer.size-text.size)
  let i := old+lead.size
  let some soname := roles.linked[0]?.bind (fun r => r.rows.find? (·.1 == 14)) | throw (IO.userError "SONAME")
  unless (SourceWindow.common p src text soname.2).isOk == false do throw (IO.userError "SONAME unexpectedly solved SET")
  let a ← IO.monoNanosNow
  let some (picked,_) ← IO.ofExcept (planPathIndices p.format src text p.sites (fun _ => true) p.fixed p.reads)
    | throw (IO.userError "planner")
  let b ← IO.monoNanosNow
  let _ ← IO.ofExcept (SourceWindow.common p src text i)
  let c ← IO.monoNanosNow
  let _ ← IO.ofExcept (resources p src text lead old)
  let d ← IO.monoNanosNow
  unless picked.all (·.2 == i) do throw (IO.userError "different numeric winner")
  IO.println s!"old={old} SONAME={soname.2} derived={i} sites={picked.length} frame={p.reads.length}"
  IO.println s!"ns planner={b-a} knownIndex={c-b} derivedResource={d-c}"
