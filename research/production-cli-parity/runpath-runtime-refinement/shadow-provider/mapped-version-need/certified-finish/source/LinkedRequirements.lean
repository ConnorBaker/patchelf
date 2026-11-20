import Patchelf.Elf.StoredNeeded
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.StoredNeeded
namespace VersionWord

private theorem map_congr {α β : Type} (xs : List α) (f g : α → Except String β)
    (eq : ∀ x ∈ xs, f x = g x) : xs.mapM f = xs.mapM g := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.mapM_cons,eq x (by simp),ih (fun y h => eq y (by simp [h]))]

theorem linked_replay {f : Format} {sites : List Site}
    (source : (requirements bs.size).run bs = .ok (((f,sites),aux),reads))
    (permit : Licensed bs ws (reads ++ sites.map Site.word)) :
    interpret (emit bs ws) = interpret bs := by
  have raw : (requirements bs.size).run (emit bs ws) = .ok (((f,sites),aux),reads) := (requirements bs.size).replay (src := bs) (dst := emit bs ws) source
    (fun _ h => emit_read permit (List.mem_append_left _ h))
  have same (s : Site) (h : s ∈ sites) : s.word.bytes (emit bs ws) = s.word.bytes bs :=
    emit_read permit (List.mem_append_right _ (List.mem_map.mpr ⟨s,h,rfl⟩))
  have decoded : sites.mapM (fun s => decode f s (s.word.bytes (emit bs ws))) =
      sites.mapM (fun s => decode f s (s.word.bytes bs)) := by
    apply map_congr
    intro s h
    rw [same s h]
  simp only [interpret,emit_size,raw,source,decoded,Bind.bind,Except.bind]

def linkedPermit (bs : ByteArray) (ws : Words) :
    Except String (PLift (interpret (emit bs ws) = interpret bs)) := do
  let ⟨(((_,ss),_),rs),seen⟩ ← marked ((requirements bs.size).run bs)
  if lic : Licensed bs ws (rs ++ ss.map Site.word) then
    return ⟨linked_replay seen lic⟩
  throw "provider word changes a section-selected requirement or dependency"

end VersionWord
