import Patchelf.Elf.MappedPathSet
import PathScalarRecords

namespace Patchelf.Research.StoredPathSource
open Elf Elf.ClassView Elf.StoredNeeded
open MappedPathSet (Plan)

def writes (p : Plan) (picked : List (PathIndex × Nat)) :=
  PathIndex.words p.format picked ++ p.fixed

/-- Original role preparation, original stored indices, finite write permissions,
and the source scalar / relocation projection. The row count is a proposed resource. -/
structure Ready (src : ByteArray) (source : PathNameSource) (tag : Nat) (text : ByteArray)
    (empty : Bool) (p : Plan) (picked : List (PathIndex × Nat)) (n : Nat) : Prop where
  prepared : MappedPathSet.prepare src source tag true (text.isEmpty && !empty) = .ok p
  first : p.sites[0]?.isSome
  indices : PathIndex.prepare p.sites text (fun _ => true) #[] p.sites.toList = .ok (some picked)
  license : Licensed src (writes p picked) p.reads
  projected : ∃ v, ∃ h : view src = .ok v,
    (PathPublication.qualifyObserved v src (writes p picked) h (some n)).isOk

theorem useful (r : Ready src source tag text empty p picked n) :
    MappedPathSet.stored src source tag text empty = .ok (emit src (writes p picked)) ∧
    ∀ s ∈ p.reads, s.bytes (emit src (writes p picked)) = s.bytes src := by
  obtain ⟨v,h,hq⟩ := r.projected
  cases eq : PathPublication.qualifyObserved v src (writes p picked) h (some n) with
  | error msg => simp [eq,Except.isOk,Except.toBool] at hq
  | ok witness =>
    obtain ⟨first,firstEq⟩ := Option.isSome_iff_exists.mp r.first
    have plan : planPathIndices p.format src text p.sites (fun _ => true) p.fixed p.reads =
      .ok (some (picked,writes p picked)) := by
      have lic := r.license
      unfold writes at lic
      simp [planPathIndices,r.indices,writes,lic,need,bind,Except.bind,pure,Except.pure]
    constructor
    · simp [MappedPathSet.stored,r.prepared,firstEq,assignPathIndices,plan,witness.down.1,
        bind,Except.bind,pure,Except.pure]
    · exact fun s hs => emit_read r.license hs

theorem retained_slice {s : Span} (r : Ready src source tag text empty p picked n)
    (outer : Span) (mem : outer ∈ p.reads) (lo : outer.pos ≤ s.pos)
    (hi : s.pos+s.len ≤ outer.pos+outer.len) :
    s.bytes (emit src (writes p picked)) = s.bytes src :=
  StoredRunpath.emit_read_inside r.license outer mem lo hi

def qualify (src : ByteArray) (source : PathNameSource) (tag : Nat) (text : ByteArray)
    (empty : Bool) (n : Nat) :
    Except String {r : Plan × List (PathIndex × Nat) // Ready src source tag text empty r.1 r.2 n} := do
  let ⟨p,hp⟩ ← marked (MappedPathSet.prepare src source tag true (text.isEmpty && !empty))
  let ⟨_,first⟩ ← stored (p.sites[0]?)
  let ⟨picked?,hi⟩ ← marked (PathIndex.prepare p.sites text (fun _ => true) #[] p.sites.toList)
  let ⟨picked,somePicked⟩ ← stored picked?
  let ⟨lic⟩ ← Soname.demand (Licensed src (writes p picked) p.reads) "stored assignments overlap"
  let ⟨v,h⟩ ← marked (view src)
  let ⟨_,hq⟩ ← marked (PathPublication.qualifyObserved v src (writes p picked) h (some n))
  return ⟨(p,picked),hp,by simp [first],hi.trans (congrArg Except.ok somePicked),lic,
    ⟨v,h,by simp [hq,Except.isOk,Except.toBool]⟩⟩

end Patchelf.Research.StoredPathSource
#print axioms Patchelf.Research.StoredPathSource.useful
