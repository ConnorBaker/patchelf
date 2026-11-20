import Unadvertise
namespace Patchelf.Research.CacheOmit
open Elf Elf.ClassView Elf.StoredNeeded
private def nonCache (r : NoteMeaning) := !(r.1 == nixCacheNoteType.toNat && r.2.1 == nixCacheOwner)
private def visible (gs : RetainedNotes) := gs.filter (!·.isEmpty)
structure WindowGroups (src : ByteArray) (ws : Words) (f : Format) (n : Nat) (areas : List RuntimeNoteArea) where
  before : RetainedNotes
  after : RetainedNotes
  original : areas.mapM (·.meanings f src) = .ok before
  retained : (areas.filter (·.segment != n)).mapM (·.meanings f (emit src ws)) = .ok after
  relation : visible after = dropCache (visible before)
private theorem consRead {f : α → Except String β} {a : α} {xs : List α}
    (head : f a = .ok x) (tail : xs.mapM f = .ok ys) :
    (a::xs).mapM f = .ok (x::ys) := by rw [List.mapM_cons,head,tail]; rfl
def qualifyGroups (src : ByteArray) (ws : Words) (f : Format) (n : Nat) :
    (areas : List RuntimeNoteArea) → Except String (WindowGroups src ws f n areas)
  | [] => return ⟨[],[],rfl,rfl,rfl⟩
  | a::as => do
    let ⟨r,head⟩ ← marked (a.meanings f src)
    let t ← qualifyGroups src ws f n as
    if selected : a.segment = n then
      let [row] := r | throw "withdrawal row contains multiple records or none"
      if active : nonCache row = false then
        return ⟨[row]::t.before,t.after,consRead head t.original,
          by simpa [selected] using t.retained, by
            rw [t.relation]; simp [visible,dropCache,List.filter_cons,nonCache] at active ⊢
            simp_all⟩
      throw "withdrawal row has another original meaning"
    else if keep : r.all nonCache && decide (Licensed src ws [a.area]) then
      have ok : Licensed src ws [a.area] := of_decide_eq_true (Bool.and_eq_true_iff.mp keep).2
      have same : a.meanings f (emit src ws) = .ok r := by
        simpa only [RuntimeNoteArea.meanings,emit_read ok (s:=a.area) (by simp)] using head
      have goods : r.filter nonCache = r :=
        List.filter_eq_self.mpr (by simpa using (Bool.and_eq_true_iff.mp keep).1)
      return ⟨r::t.before,r::t.after,consRead head t.original,
        by simpa [selected] using consRead (f := fun a : RuntimeNoteArea => a.meanings f (emit src ws)) same t.retained,by
          cases r with
          | nil => simpa [visible,dropCache] using t.relation
          | cons x xs =>
            have ds : dropCache (visible ((x::xs)::t.before)) = (x::xs)::dropCache (visible t.before) := by
              change visible ((visible ((x::xs)::t.before)).map (List.filter nonCache)) = _
              rw [show visible ((x::xs)::t.before) = (x::xs)::visible t.before from rfl,List.map_cons,goods]
              rfl
            change (x::xs)::visible t.after = _
            rw [ds,t.relation]⟩
    else throw "nonselected mapped NOTE contains a cache or overlaps the writes"
end Patchelf.Research.CacheOmit
