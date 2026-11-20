import GrowingCaller
import GrowingNameMeaning
import GrowthVersionJoin
open Patchelf.Elf Encoder ClassView MappedPathSet
namespace FixedOrigin.Normal

structure Reading (src text dst : ByteArray) (before : PathNameSource) where
  role : PathNameSource
  seen : pathNameSource dst = .ok (some role)
  requested : normalize role.meaning = setMeaning before.meaning text false
  policy : (policies role == policies before) = true
  versions : CacheVersions.Readings src dst before role

theorem Reading.version (a : Reading src text dst before) :
    PathVersionNeeds.check src before dst a.role = .ok () := by
  have h := Version.accepted a.versions
  cases e : PathVersionNeeds.check src before dst a.role <;> simp_all [PathVersionNeeds.checkAfter, bind, Except.bind, pure, Except.pure]

private def read (src text : ByteArray) (before : PathNameSource) (o : Version.Output dst)
    (names : Except String {r : PathNameSource // pathNameSource dst = .ok (some r)}) :
    Except String (Reading src text dst before) := do
  let ⟨r,seen,requested,policy⟩ ← GrowingNames.meaning before text false names
  let versions ← Version.certify src o before r
  return ⟨r, seen, eq_of_beq requested, policy, versions⟩

theorem Core.originalRoom (p : Core src text) :
    p.a.r.start+(p.a.r.stop-p.a.r.start) ≤ src.size := by
  rw [Nat.add_sub_of_le p.a.q.ordered]
  exact p.a.q.oldFit

theorem Core.plannedRoom (p : Core src text) :
    p.a.r.start+(p.a.r.stop-p.a.r.start) ≤ encodedFileSize p.a.table.placed := by
  rw [Nat.add_sub_of_le p.a.q.ordered]
  exact p.a.q.clear.1

def Core.readBoth (p : Core src text) :
    Except String (Reading src text p.raw p.start.s × Reading src text p.out p.start.s) := do
  let q := p.a.q
  let raw ← read src text p.start.s (Version.encoded p.a.table.placed) (GrowingNames.captureEncoded p.view)
  let last ← read src text p.start.s (Version.filled src p.a.table.placed _ _ p.originalRoom p.plannedRoom)
    (GrowingNames.capture p.view src p.a.r q.ordered q.oldFit q.clear)
  return (raw,last)
end FixedOrigin.Normal
#print axioms FixedOrigin.Normal.Core.readBoth
