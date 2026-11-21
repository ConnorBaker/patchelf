import Qualify
import Election
import Decode

namespace PackageRpath.Action
open Patchelf.Elf ClassView StoredNeeded StoredRunpath RetagPackage

def tagWords (h : Header) (rs : List Row) : Words :=
  rs.zipIdx.filterMap fun (r,i) => if r.1=29 then
    let s := h.field i .tag
    some (s,encode h.v.format s.len 15)
  else none

def original (src : ByteArray) := acquire src (fun _ : Unit => ([] : Words)) fun h rs =>
  pure ((),rs,[h.dyn.file])

def support (r : Rights src [] refs) := r.pool :: r.head.pool.file :: r.head.field r.rows.length .tag ::
  (r.rows.zipIdx.flatMap (fun (row,i) => if row.1=29 then [r.head.field i .value]
      else [r.head.field i .tag,r.head.field i .value])) ++ r.trace

private theorem coordinate (xs : List Row) {k : Nat} (a : 15≠k) (b : 29≠k) :
    uniqueValue (xs.map promote) k = uniqueValue xs k := by
  suffices z : (xs.map promote).filter (fun r => r.1==k) = xs.filter (fun r => r.1==k) by
    simp only [uniqueValue,z]
  induction xs with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨t,x⟩ := r
    by_cases h : t=29 <;> simp_all [promote,List.filter_cons]

private theorem projected (pool : ByteArray) (xs : List Row) (old : Array (Nat × ByteArray))
    (before : refStrings pool xs.toArray = .ok old) :
    refStrings pool (xs.map promote).toArray = .ok (old.map promote) := by
  have n := tag_refs pool xs.toArray
  simpa only [← List.map_toArray,before] using n

def repaired (r : Rights src [] refs) (l : Licensed src (tagWords r.head r.rows) (support r))
    (p : Prefix src (tagWords r.head r.rows) (support r) r.head (r.rows.map promote)) :
    Rights src (tagWords r.head r.rows) (refs.map promote) :=
  { head := r.head, trace := r.trace, frame := support r, index := r.index,
    rows := r.rows.map promote, pool := r.pool, roots := r.roots, election := r.election,
    table := r.table, origin := r.origin, same := r.same, fits := r.fits,
    sectionIndex := r.sectionIndex, sectionElection := r.sectionElection,
    selectedSection := r.selectedSection, linkedPool := r.linkedPool,
    stringType := r.stringType, sectionFits := r.sectionFits, linkedCopied := by simp [support],
    linkedNames := projected _ _ _ r.linkedNames, copied := by intro s hs; simp [support,hs],
    poolCopied := by simp [support], license := l, scan := p,
    mapped := by
      unfold RuntimePathStop.pool
      rw [coordinate r.rows (by decide : 15≠5) (by decide), coordinate r.rows (by decide : 15≠10) (by decide)]
      exact r.mapped,
    names := projected _ _ _ r.names }
end PackageRpath.Action
