import VersionForecast
open Patchelf Elf ClassView StoredNeeded MappedPathSet I386Image PoolIndex PoolSource

def main (args : List String) : IO Unit := do
  let [input] := args | throw (IO.userError "expected original")
  let src ← IO.FS.readBinFile input
  let raw := "$ORIGIN/../lib".toUTF8
  let s ← IO.ofExcept (start src raw true)
  let q ← IO.ofExcept (PoolIndex.enroll s)
  let ⟨target,_,_⟩ ← IO.ofExcept (Staged.acceptedNames q)
  let ⟨found⟩ ← IO.ofExcept (demand (q.next.reads.any (fun span => decide (span=s.plan.area))=true) "copied pool")
  have wire : s.plan.area.bytes (image (Staged.combined q) src)=copied s.plan raw := by
    obtain ⟨span,mem,eq⟩ := List.any_eq_true.mp found
    rw [←Staged.result_combined q]
    exact (emit_read (license_eq.mp q.license) (of_decide_eq_true eq ▸ mem)).trans s.first.wire
  let ⟨got,_⟩ ← IO.ofExcept (MovedVersions.forecast q target wire)
  let some fresh ← IO.ofExcept (pathNameSource q.result) | throw (IO.userError "no runtime target")
  let actual ← IO.ofExcept (versionResources q.result fresh)
  unless got == actual do throw (IO.userError "fresh span sequence differs")
  let names := got.filter (fun sp => s.plan.area.overlaps sp)
  let old ← IO.ofExcept (versionResources src s.source)
  let some (_,oldPool) := (← IO.ofExcept (pools src s.source)).head? | throw (IO.userError "no original pool")
  let rehome := fun (x : Span) => if oldPool.overlaps x then
    (⟨s.plan.area.pos+(x.pos-oldPool.pos),x.len⟩ : Span) else x
  unless old.map rehome == actual do throw (IO.userError "original span transport differs on this fixture")
  let offsets := names.map (fun x => (x.pos-s.plan.area.pos,x.len))
  IO.println s!"{got.length} spans, {names.length} name spans at pool {s.plan.area.pos}, multiplicities {offsets.eraseDups.map (fun x => (x,offsets.count x))}; original span transport agrees"
