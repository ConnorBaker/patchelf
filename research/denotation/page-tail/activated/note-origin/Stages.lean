import Patchelf.CLI.Flags
open Patchelf Elf CLI ClassView
private def verdict (x : Except String α) : String := match x with | .ok _ => "ok" | .error e => e

theorem aarch64RetainStartupTable (src out : ByteArray) (page : Option Nat) (h : src[18]? = some 183) :
    retainStartupTable src out page = .ok out := by simp [retainStartupTable, h]; rfl
#guard (recordsIn ⟨true,false⟩ ⟨2,⟨0,20⟩,4,true⟩ ⟨Array.replicate 20 0⟩
    (fun kind _ name desc => some (kind,name.len,desc.len))).toOption == some [(0,0,0)]

def main (args : List String) : IO Unit := do
  let [file,dst] := args | throw <| IO.userError "SOURCE DEST"
  let src ← IO.FS.readBinFile file
  let out ← IO.FS.readBinFile dst
  let p ← IO.ofExcept ((parse src).mapError parseErrorMessage)
  let v ← IO.ofExcept (view src)
  let some s ← IO.ofExcept (pathNameSource src) | throw <| IO.userError "no source"
  let a : FlagArgs := {flags:=["--force-rpath"], values:=[("--output",.inl dst),("--set-rpath",.inr "Z".toUTF8)],files:=#[file]}
  let opts : Options := {forceRpath:=true,outputPath:=some ⟨dst⟩}
  IO.println s!"genericNotes={verdict (roleNotes src)} named={p.elf.findIdxByName ResolutionCache.sectionName.toUTF8} runtime={reprStr ((v.runtimeCacheNotes src).map fun ns => ns.map fun n => (n.segment,n.record.pos,n.record.len))} prepare={verdict (ResolutionCache.prepareEdit src p.elf)}"
  IO.println s!"target.valid={(validateBytes out).isOk} mappedSet={verdict (MappedPathSet.check src s "Z".toUTF8 true out)} publishCandidate={verdict (pathOrNeededBytes a opts src out)}"
  let result ← (preferredPathOutput a opts src).toBaseIO
  IO.println s!"preferred={match result with | .ok _ => "ok" | .error e => e.toString}"
