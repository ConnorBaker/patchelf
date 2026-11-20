import CollectRoles
import ValidRoles
import GrowingCaller
import GrowingPathSource
import TypedVersionNames
import VersionTraceEnroll
import SymbolEndpoints
import GrowingRelocations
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

def observed (src text : ByteArray) (s : PathNameSource) (old : pathNameSource src = .ok (some s))
    (r : PathNameSource) (fresh : pathNameSource dst = .ok (some r))
    (orig : GrowingNames.SymbolTrace.Observation src s) (target : GrowingNames.SymbolTrace.Observation dst r)
    (q : Version.Output dst) (license : Version.NameSource)
    (objects : Objects.Retained src dst s r) (reloc : retainRuntimeRelocations src dst = .ok ()) :
    Except String (PLift (Reopened src text dst s r false)) := do
  let ⟨syms⟩ ← GrowingNames.SymbolTrace.compare text orig target
  let ⟨requested,policy⟩ ← originalEffects text s r (references old) (references fresh) syms
  let versions ← Version.traceVersions license src q orig target syms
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

def fromOriginal {text dest file : String} (src : ByteArray) (lit : Literal text dest file) :
    Except String {out : ByteArray // Publishes text dest file src out false ∧
      ∃ raw before rawRole finalRole, ∃ r : FileTrailer.Interval,
        pathNameSource src = .ok (some before) ∧
        Reopened src text.toUTF8 raw before rawRole false ∧
        Reopened src text.toUTF8 out before finalRole false ∧
        out.extract r.start r.stop = src.extract r.start r.stop} := do
  let p ← core src text.toUTF8
  let x ← GrowingNames.SymbolTrace.original src p.start.s p.start.role.capture
  let q := p.a.q
  let ⟨raw,rr⟩ ← GrowingNames.captureEncoded p.view
  let ⟨final,fr⟩ ← GrowingNames.capture p.view src p.a.r q.ordered q.oldFit q.clear
  let y ← GrowingNames.SymbolTrace.encoded p.view raw rr
  let z ← GrowingNames.SymbolTrace.planned p.view src p.a.r q.ordered q.oldFit q.clear final fr
  let license ← Version.elected p.a.file.resources
  let ⟨rawReloc,finalReloc⟩ ← p.relocations
  let rn ← Objects.rawNominal p.a.table.placed raw
  let fn ← Objects.filledNominal src p.a.table.placed _ _ final (bounds p).1 (bounds p).2
  let ro ← Objects.Independent.retained src (Objects.Independent.encoded p.view) p.start.s raw rn
  let fo ← Objects.Independent.retained src
    (Objects.Independent.filled p.view src p.a.r q.ordered q.oldFit q.clear) p.start.s final fn
  let ⟨r⟩ ← observed src text.toUTF8 _ p.start.role.capture raw rr x y (Version.encoded _) license ro rawReloc
  let ⟨f⟩ ← observed src text.toUTF8 _ p.start.role.capture final fr x z
    (Version.filled src p.a.table.placed _ _ (bounds p).1 (bounds p).2) license fo finalReloc
  let result := p.literal r f lit
  return ⟨p.out,result.1,p.raw,p.start.s,raw,final,p.a.r,p.start.role.capture,r,f,result.2.2.2⟩
end FixedOrigin.Normal.Structural
#print axioms FixedOrigin.Normal.Structural.fromOriginal
