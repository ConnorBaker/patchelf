import RolePoolQualified
import DerivedEffects
import OriginalSchedule
import ValidRoles
import GrowingCaller
import CellPools
import CertifiedOwner
import PathRoleOrigins
import TypedVersionNames
import VersionTraceEnroll
import SymbolEndpoints
import OwnedGrowingRelocations
import BackedRetention
open Patchelf.Elf ClassView MappedPathSet
open OriginalComparison.ForceCLI
open FixedOrigin.GrowingNames.Transport
open Encoder
namespace FixedOrigin.Normal.Structural

theorem references {src : ByteArray} {s : PathNameSource} (seen : pathNameSource src = .ok (some s)) :
    References s := by
  obtain ⟨linked,worlds⟩ := validSource seen
  exact ⟨fun i hi => linked _ (by simp),
    fun i hi j hj => worlds _ (List.getElem_mem hi) _ (List.getElem_mem hj)⟩

local instance : LawfulBEq ByteArray := byteArrayLawfulBEq

def observed (src text : ByteArray) {h : GrowRows.Source src e text} (g : NamesOf h) (before : Array (Nat × Nat)) (base len : Nat) (s : PathNameSource) (old : pathNameSource src = .ok (some s))
    (r : PathNameSource) (fresh : pathNameSource dst = .ok (some r))
    (orig : GrowingNames.SymbolTrace.Observation src s) (target : GrowingNames.SymbolTrace.Observation dst r) (origins : GrowingNames.SymbolTrace.Origins target)
    (q : Version.Output dst) (pool : Version.PoolOrigin dst (Version.editedPool h))
    (readPools : Pools r (Version.editedPool h).bytes) (rows : RoleSchedule r (before.map (edit base len h.v.dynstr.size)))
    (objects : Objects.Retained src dst s r) (reloc : retainRuntimeRelocations src dst = .ok ()) :
    Except String (PLift (Reopened src text dst s r false)) := do
  let ⟨syms⟩ ← GrowingNames.SymbolTrace.Licensed.compare g.kept pool orig target origins readPools
  let ⟨requested,policy⟩ ← sourceEffects g before base len s r (references old) (references fresh) syms readPools rows
  let versions ← Version.traceVersions src q orig target syms pool g.kept
    (fun i hi j hj => .ok ⟨poolEvidence fresh i hi j hj⟩)
  have h := Version.accepted versions
  have v : PathVersionNeeds.check src s dst r = .ok () := by
    cases e : PathVersionNeeds.check src s dst r <;> simp_all [PathVersionNeeds.checkAfter,bind,Except.bind,pure,Except.pure]
  return ⟨⟨fresh,requested,by simp [policy],reloc,
    ⟨objects.value,objects.value,objects.original,objects.emitted,objects.guard⟩,v⟩⟩

private theorem bounds (p : Core src text) :
    p.a.r.start + (p.a.r.stop-p.a.r.start) ≤ src.size ∧
    p.a.r.start + (p.a.r.stop-p.a.r.start) ≤ encodedFileSize p.a.table.placed := by
  rw [Nat.add_sub_of_le p.a.q.ordered]
  exact ⟨p.a.q.oldFit,p.a.q.clear.1⟩

def fromOriginal {text dest file : String} (src : ByteArray)
    (lit : Literal text dest file) :
    Except String {out : ByteArray // Publishes text dest file src out false ∧
      ∃ raw before rawRole finalRole, ∃ r : FileTrailer.Interval,
        pathNameSource src = .ok (some before) ∧
        Reopened src text.toUTF8 raw before rawRole false ∧
        Reopened src text.toUTF8 out before finalRole false ∧
        out.extract r.start r.stop = src.extract r.start r.stop} := do
  let p ← core src text.toUTF8
  let x ← GrowingNames.SymbolTrace.original src p.start.s p.start.role.capture
  let q := p.a.q
  let ⟨⟨raw,rr,y⟩,yOrigins⟩ ← GrowingNames.SymbolTrace.originEncoded p.view
  let ⟨⟨final,fr,z⟩,zOrigins⟩ ← GrowingNames.SymbolTrace.originPlanned p.view src p.a.r q.ordered q.oldFit q.clear
  let names ← sourceNames p.a.file.resources
  let ⟨base,len,schedule⟩ ← originalSchedule p.a.file.resources p.a.table
  let empty : FileTrailer.Interval := ⟨0,0⟩
  have rr' : pathNameSource (GrowingNames.filled ByteArray.empty _ empty) = .ok (some raw) := by
    simpa only [empty,GrowingNames.zeroFilled] using rr
  let ⟨rawRows⟩ ← readSchedule schedule p.view ByteArray.empty empty (Nat.le_refl 0) (Nat.zero_le _)
    (GrowingNames.zeroClear _) raw rr'
  let ⟨finalRows⟩ ← readSchedule schedule p.view src p.a.r q.ordered q.oldFit q.clear final fr
  let ⟨_,win⟩ ← Version.selectedWindow p.a.file.resources p.a.table
  let ⟨rawReloc,finalReloc⟩ ← p.ownedRelocations
  let rn ← Objects.rawNominal p.a.table.placed raw
  let fn ← Objects.filledNominal src p.a.table.placed _ _ final (bounds p).1 (bounds p).2
  let ro ← Objects.Independent.retained src (Objects.Independent.encoded p.view) p.start.s raw rn (Objects.Independent.certifiedOwner p.a.file.resources p.a.table)
  let fo ← Objects.Independent.retained src
    (Objects.Independent.filled p.view src p.a.r q.ordered q.oldFit q.clear) p.start.s final fn (Objects.Independent.certifiedOwner p.a.file.resources p.a.table)
  let rawPool := Version.PoolOrigin.raw p.view win
  let finalPool := Version.PoolOrigin.restored p.view src p.a.r q.ordered q.oldFit q.clear win
  let ⟨rp⟩ ← rawPool.roles rr
  let ⟨fp⟩ ← finalPool.roles fr
  let ⟨r⟩ ← observed src text.toUTF8 names schedule.before base len _ p.start.role.capture raw rr x y yOrigins (Version.encoded _)
    rawPool rp rawRows ro rawReloc
  let ⟨f⟩ ← observed src text.toUTF8 names schedule.before base len _ p.start.role.capture final fr x z zOrigins
    (Version.filled src p.a.table.placed _ _ (bounds p).1 (bounds p).2)
    finalPool fp finalRows fo finalReloc
  let result := p.literal r f lit
  return ⟨p.out,result.1,p.raw,p.start.s,raw,final,p.a.r,p.start.role.capture,r,f,result.2.2.2⟩
end FixedOrigin.Normal.Structural
#print axioms FixedOrigin.Normal.Structural.fromOriginal
