import Caller
import FreeCell
open Patchelf Elf ClassView StoredNeeded CLI SourceWindow
namespace Within

private theorem unlicensed (f k : ByteArray) (i : Fin f.size) (old mask : UInt8) :
    (f[i] :: FileByte.bytes).find? (accepts (FileByte.restrictions f.data k.data i) old mask) = preferred f k i old mask := by
  simp only [List.find?_cons,preferred,accepts]; split <;> rename_i h <;> simp only [h,Bool.false_eq_true,↓reduceIte] <;> rfl

private theorem first {xs : List α} {p q : α → Bool} (found : xs.find? p = some b) (ok : q b = true) :
    xs.find? (fun x => p x && q x) = some b := by
  obtain ⟨good,l,r,eq,no⟩ := List.find?_eq_some_iff_append.mp found
  exact List.find?_eq_some_iff_append.mpr ⟨by simp [good,ok],l,r,eq,fun a ha => by
    have := no a ha; simp_all⟩

theorem same (src key : ByteArray) (ws : Words) (uses : List Span) (i : Fin src.size) (mask : UInt8)
    (original : Licensed src ws oldReads) :
    let file := emit src ws
    let j : Fin file.size := ⟨i,by simpa only [file,emit_size] using i.isLt⟩
    let allow := fun b => decide (Licensed src (word i b::ws) uses)
    pick file key j src[i] mask allow = (preferred file key j src[i] mask).filter allow := by
  intro file j allow
  cases eq : (preferred file key j src[i] mask).filter allow with
  | some b =>
    obtain ⟨hit,legal⟩ := Option.filter_eq_some_iff.mp eq
    exact first ((unlicensed ..).trans hit) legal
  | none =>
    cases got : pick file key j src[i] mask allow with
    | none => rfl
    | some b =>
      have yes := (feasible file key j src[i] mask allow).mp (Option.isSome_iff_exists.mpr ⟨b,got⟩)
      obtain ⟨v,⟨bits,clear⟩,ok⟩ := yes
      have lic : Licensed src (cell i v::ws) uses := of_decide_eq_true ok
      obtain ⟨x,hx,hl⟩ := preferred_licensed src key ws uses i mask (baseFromSource original lic)
        ⟨v,bits,by simpa only [←FileByte.infix_iff,Bool.not_eq_true] using clear,lic⟩
      have good : allow x = true := decide_eq_true hl
      have impossible := (Option.filter_eq_some_iff.mpr ⟨hx,good⟩ : (preferred file key j src[i] mask).filter allow = some x)
      cases eq.symm.trans impossible

end Within
#print axioms Within.same
