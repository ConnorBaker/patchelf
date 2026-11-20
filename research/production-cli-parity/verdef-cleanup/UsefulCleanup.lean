import SelectionResources
import Dispatch
import Obsolete
namespace Patchelf.Research.VerdefPath
open Elf ClassView

/-- The returned bytes establish the actual section, runtime and version-name
    readings and remove the old text at the chosen occurrence. Eligibility only
    examines the source file, the request, and the elected source resources. -/
theorem useful_cleanup (a : Input) (src text : ByteArray) (force : Bool) (page : Nat)
    (e : Selection a) (g : Gates a src text force) (r : ReadResources a src text)
    (q : SelectionResources a src e)
    (present : a.refs.any (fun (t,_) => t == 15 || t == 29) = true) :
    let expected := a.refs.map (editedRef (a.oldTag src) text)
    let lo := (a.window src).pos
    ∃ dst, setClassPath src text force none page false = .ok dst ∧ view dst = .ok a.v ∧
      a.v.dynamicStrings dst = .ok expected ∧ runtimeStrings a.v dst = .ok expected ∧
      a.v.versionDefinitions dst = .ok a.defs ∧ dst.extract lo (lo+a.old.size) ≠ a.old ∧
      ∀ k, text.size < k → k < a.old.size → dst[lo+k]? = some 88 := by
  intro expected lo
  let dst := a.output src text
  obtain ⟨size,away,_,_,refs,names⟩ := range_reads a src text force g r
  have fr : Frame src dst (a.window src) := ⟨size,fun j h => away j (by
    change j < (a.window src).pos ∨ (a.window src).pos+(a.old.size+1) ≤ j at h
    omega)⟩
  have parsed := (fr.freshView q.magic q.wide q.little q.revision q.headerSize
    q.headerClear q.programClear q.sectionClear).trans g.source
  have named := (fr.dynamicStrings a.v a.dyn a.pool e.ns q.names q.namesFit q.namesClear
    g.dynamic g.pool q.dynKind q.poolKind q.linked a.active g.active q.dynamicClear).trans refs
  let p := a.v.format.field src a.v.format.program (a.v.phBase e.di)
  have off : a.dyn.file.pos = p .offset := congrArg Span.pos q.origin
  have extent : a.dyn.file.len = p .fileSize := congrArg Span.len q.origin
  have mapped : a.v.backing src (p .address) (p .fileSize) = .ok a.dyn.file := by
    rw [←show a.dyn.addr = p .address from q.address,←extent]; exact q.dynamicBacking
  have runtime := (fr.runtimeStrings a.v e.di q.pht a.dyn.file a.pool.file a.active a.pool.addr
    q.dynamicIndex mapped off g.active q.dynamicClear q.coordinateAddress q.coordinateSize g.backing).trans refs
  have ver := fr.versionDefinitions a.v a.dyn a.pool e.defs e.ns e.di a.ds a.defs.index e.count
    a.active a.defs g.definitions q.names q.namesFit q.namesClear q.pht g.dynamic g.pool
    q.poolIndex q.defIndex q.defSection q.dynamicIndex q.dynamicBacking a.dyn.file mapped q.origin
    g.active q.dynamicClear g.active q.dynamicClear q.count q.poolAddress q.poolSize g.backing
    q.defAddress q.defBacking q.defHeaderClear q.defFits q.defClear
  have after := definitionNames_of_hits (newPool := ⟨a.pool.file.bytes dst⟩) q.rawNames
    (fun x hx => names x.1 x.2 hx (definitionNames_source_hits q.rawNames x hx))
  rw [after] at ver
  have version : a.v.versionDefinitions dst = .ok a.defs := ver
  have step := checked_reads a src text parsed named runtime version
  have success := ((path_dispatch a src text page force g present).trans (equation a src text force g)).trans step
  exact ⟨dst,success,parsed,named,runtime,version,old_occurrence_gone a src text force g r⟩

end Patchelf.Research.VerdefPath
