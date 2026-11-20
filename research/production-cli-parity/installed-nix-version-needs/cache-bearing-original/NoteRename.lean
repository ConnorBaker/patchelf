import OwnedErase
namespace Patchelf.Elf.ResolutionCache.Phases
open ClassView

def reindex (a : RuntimeNoteArea) (j : Nat) := {a with segment := j}
def renameNote (j : Nat) (n : RuntimeCacheNote) := {n with segment := j}

private theorem walk_map (f : Format) (bs : ByteArray) (s : Nat → Span → Span → Span → Option α)
    (ren : α → β) (align : Nat → Nat) (p : Nat) (acc : List α) (fuel : Nat) :
    recordsIn.walk f bs (fun k r n d => (s k r n d).map ren) align p (acc.map ren) fuel =
      (recordsIn.walk f bs s align p acc fuel).map (List.map ren) := by
  induction fuel generalizing p acc with
  | zero => simp [recordsIn.walk,pure,Except.pure,Except.map]
  | succ fuel ih =>
    simp only [recordsIn.walk,pure_bind]
    split
    · simp [pure,Except.pure,Except.map]
    · split
      · simp [pure,Except.pure,Except.map]
      · generalize s _ _ _ _ = chosen
        cases chosen with
        | none => exact ih _ acc
        | some a => exact ih _ (a::acc)

theorem no_cache_preserved (f : Format) (a : RuntimeNoteArea) (j : Nat) (bs : ByteArray)
    (old : cacheNotesIn f a bs = .ok []) :
    cacheNotesIn f (reindex a j) bs = .ok [] := by
  let select := fun k (record name desc : Span) => if k == nixCacheNoteType.toNat && name.bytes bs == nixCacheOwner then
    some (RuntimeCacheNote.mk a.segment a.area ⟨a.area.pos+record.pos,record.len⟩ ⟨a.area.pos+desc.pos,desc.len⟩)
    else none
  have walk := walk_map f bs select (renameNote j) (fun n => (n+a.alignment-1)/a.alignment*a.alignment) 0 [] (bs.size/12+1)
  unfold cacheNotesIn recordsIn at old ⊢
  simp only [reindex]
  have se : (fun (k : Nat) (r n d : Span) => if k == nixCacheNoteType.toNat && n.bytes bs == nixCacheOwner then
    some (RuntimeCacheNote.mk j a.area ⟨a.area.pos+r.pos,r.len⟩ ⟨a.area.pos+d.pos,d.len⟩) else none)
    = (fun k r n d => (select k r n d).map (renameNote j)) := by
    funext k r n d; simp only [select]; split <;> rfl
  rw [se]
  simp only [List.map_nil] at walk
  rw [walk]
  let checked := need (bs.size == a.area.len && decide (a.alignment ≥ 4)) "invalid runtime NOTE window"
  let data := recordsIn.walk f bs select (fun n => (n+a.alignment-1)/a.alignment*a.alignment) 0 [] (bs.size/12+1)
  let done := fun (xs : List RuntimeCacheNote) => do
    need (a.sharedOrigin || xs.isEmpty) "mapped cache location depends on the loader page size"
    pure xs
  change ((do checked; data) >>= done) = .ok [] at old
  change ((do checked; data.map (List.map (renameNote j))) >>= done) = .ok []
  cases hc : checked <;> cases hd : data with
  | error e => simp [hc,hd,bind,Except.bind] at old ⊢
  | ok xs =>
    cases xs <;> cases ha : a.sharedOrigin <;> simp_all [done,need,bind,Except.bind,pure,Except.pure,Except.map]

end Patchelf.Elf.ResolutionCache.Phases
