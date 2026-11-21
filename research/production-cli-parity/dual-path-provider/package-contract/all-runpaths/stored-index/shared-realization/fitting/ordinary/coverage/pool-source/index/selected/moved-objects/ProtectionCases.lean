import MovedObjects
import FlagGate
open Patchelf Elf ClassView MappedPathSet PoolSource StoredNeeded I386Image PoolIndex
private def wire {s : Start src raw force} (q : Second s) : E (PLift
    (s.plan.area.bytes (image (Staged.combined q) src) = copied s.plan raw)) := do
  let ⟨member⟩ ← demand (q.next.reads.any (fun a => decide (a=s.plan.area))=true) "missing pool reader"
  return ⟨by
    obtain ⟨a,ha,eq⟩ := List.any_eq_true.mp member
    have read := emit_read (license_eq.mp q.license) (of_decide_eq_true eq ▸ ha : s.plan.area ∈ q.next.reads)
    rw [←Staged.result_combined q]
    exact read.trans s.first.wire⟩

def main (args : List String) : IO Unit := do
  let [path,dest] := args | throw (IO.userError "input output")
  let src ← IO.FS.readBinFile path
  let raw := "$ORIGIN/../lib".toUTF8
  let old := "$ORIGIN/".toUTF8
  let s ← IO.ofExcept (start src raw true)
  let q ← IO.ofExcept (enroll s)
  let ⟨t,_,_⟩ ← IO.ofExcept (Staged.acceptedNames q)
  let ⟨wired⟩ ← IO.ofExcept (wire q)
  let oldPools ← IO.ofExcept (pools src s.source)
  let newPools ← IO.ofExcept (pools q.result t)
  let areas := (oldPools ++ newPools).map (fun (_,p) => Span.mk (p.pos+14774) old.size) |>.eraseDups
  unless areas.length==2 && areas.all (fun a => q.result.extract a.pos (a.pos+a.len+1)==old.push 0) do
    throw (IO.userError "independently elected libzstd pool occurrences differ")
  let ⟨reads,_⟩ ← IO.ofExcept (Moved.objects q t wired areas)
  let real ← IO.ofExcept (objectProtectionAt q.result t (pure areas))
  unless reads==real do throw (IO.userError "physical support differs from reached object reader")
  let decl ← IO.ofExcept (pathObjects q.result t)
  let mut mapped := #[]
  for (_,rs) in t.worlds do
    for r in rs do
      let dyn ← IO.ofExcept (runtimeObjects q.result t r)
      let rs ← IO.ofExcept (mappedObjectReads r.layers q.result.size ((decl++dyn).map (·.memory)) areas)
      mapped := mapped.push rs.length
  IO.println s!"actual per-role mapped physical supports {mapped}"
  let actual ← IO.ofExcept (cleanup src s.source q.result (moved := true))
  let moved ← IO.ofExcept (moveRawPool src s.source raw true)
  unless moved==q.result do throw (IO.userError "normal mover differs from the originally scheduled target")
  let pe ← IO.ofExcept ((parse src).mapError (fun err => (ValidateFailure.parseFailed err).message))
  let normal ← IO.ofExcept (CLI.moveOrdinaryPool src pe.elf raw)
  unless normal==actual do throw (IO.userError "normal fallback differs from cleanup bytes")
  IO.FS.writeBinFile dest actual
  IO.println s!"{reads.length} ordered spans, {decl.length} declared file objects, {t.worlds.length} worlds"
  for a in areas do
    let hits := (List.range a.len).map fun i =>
      (reads.filter (fun r => r.pos ≤ a.pos+i && a.pos+i < r.pos+r.len)).length
    let bytes := (a.bytes actual).data.toList.map UInt8.toNat
    IO.println s!"{a.pos} protected multiplicities {hits}; emitted {bytes}"
