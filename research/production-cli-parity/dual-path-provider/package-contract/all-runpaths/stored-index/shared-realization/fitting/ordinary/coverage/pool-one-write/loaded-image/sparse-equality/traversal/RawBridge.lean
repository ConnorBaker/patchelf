import Algebra
import Patchelf.Elf.ClassObjects
open Patchelf Elf ClassView
namespace ObjectBlocks
abbrev BlockMap := Std.ExtHashMap Nat ByteArray
def rawConsumer (n : Nat) : Consumer n BlockMap where
  empty := ∅
  assign k pos part _ _ prior := (put (n,prior) k pos part).2

theorem forget (n : Nat) : Hom (blockConsumer n) (rawConsumer n) Subtype.val :=
  ⟨rfl, fun _ _ _ _ _ _ => rfl⟩

private def originalBlock (file : ByteArray) (n off first last k : Nat) (prior : BlockMap) :
    Except String (ForInStep BlockMap) := do
  let base := k*4096
  let lo := max first base
  let part := file.extract (off+(lo-first)) (off+(min last (base+4096)-first))
  if part.data.all (· == 0) then return .yield prior
  let len := min 4096 (n-base)
  let block := if part.size == len then part else
    part.copySlice 0 (prior[k]?.getD (ByteArray.mk (Array.replicate len 0))) (lo-base) part.size
  return .yield (prior.insert k block)

private theorem block_step (s : Span) (src : ByteArray) (a b off : Nat)
    (ha : s.pos ≤ a ∧ a ≤ s.pos+s.len) (hb : s.pos ≤ b ∧ b ≤ s.pos+s.len) (prior : BlockMap) :
    let first := a-s.pos
    let stop := first+min (b-a) (src.size-off)
    forIn [first/4096:(stop+4095)/4096] prior (originalBlock src s.len off first stop) =
      paint s src off ha hb (rawConsumer s.len) prior := by
  simp only [paint,visit,forIn,Std.Legacy.Range.forIn'_eq_forIn'_range']
  apply List.forIn'_congr rfl rfl
  intro k hk old
  dsimp only [originalBlock,Id.run]
  split <;> rfl

private def originalCell (src : ByteArray) (s : Span) (ls : List LoadPages) (ab : Nat × Nat) (prior : BlockMap) :
    Except String (ForInStep BlockMap) := do
  let (a,b) := ab
  if a == b then return .yield prior
  match initialByte ls a with
  | .missing => throw "inaccessible i386 relocation memory"
  | .zero => return .yield prior
  | .file off =>
    need (off+(b-a) ≤ Layout.roundUp src.size 4096) "i386 mapping extends past its backing file"
    let first := a-s.pos
    let stop := first+min (b-a) (src.size-off)
    let final ← forIn [first/4096:(stop+4095)/4096] prior (originalBlock src s.len off first stop)
    return .yield final

private theorem cell_step (src : ByteArray) (s : Span) (ls : List LoadPages) (ab : Nat × Nat)
    (mem : ab ∈ (EffectiveCell.cuts ls s).zip ((EffectiveCell.cuts ls s).drop 1)) (prior : BlockMap) :
    originalCell src s ls ab prior = ForInStep.yield <$> cell ls s src (rawConsumer s.len) ab mem prior := by
  rcases ab with ⟨a,b⟩
  dsimp only [originalCell,cell]
  by_cases same : (a == b) = true
  · simp only [same,if_true,map_pure]
  · simp only [if_neg same,pure_bind]
    cases eq : initialByte ls a with
    | missing => rfl
    | zero => rfl
    | file off =>
      have ha := EffectiveCell.members (List.of_mem_zip mem).1
      have hb := EffectiveCell.members (List.mem_of_mem_drop (List.of_mem_zip mem).2)
      dsimp only
      rw [block_step s src a b off ha hb prior]
      by_cases bound : off+(b-a) ≤ Layout.roundUp src.size 4096
      · simp only [need,bound,decide_true,if_true,pure_bind,bind_pure_comp]
      · simp [need,bound]

private def plain (v : View) (src : ByteArray) (ls : List LoadPages) (s : Span) : Except String ObjectPayload := do
  let stop := s.pos+s.len
  need (stop ≤ 256^v.format.word) "object extent exceeds address space"
  if let some page := ls.reverse.find? fun p => p.fileVA.overlaps s || p.zeroVA.overlaps s then
    if page.readable && page.zeroVA.pos ≤ s.pos && stop ≤ page.zeroVA.pos+page.zeroVA.len then
      return (s.len,{})
  let cuts := EffectiveCell.cuts ls s
  let out ← forIn (cuts.zip (cuts.drop 1)) (∅ : BlockMap) (originalCell src s ls)
  return (s.len,out)

private theorem plain_raw (v : View) (src : ByteArray) (ls : List LoadPages) (s : Span) :
    objectPayload v src ls s = plain v src ls s := by rfl

private theorem visits (s : Span) (src : ByteArray) (ls : List LoadPages) :
    let cuts := EffectiveCell.cuts ls s
    forIn (cuts.zip (cuts.drop 1)) (∅ : BlockMap) (originalCell src s ls) =
      visit (cuts.zip (cuts.drop 1)) (rawConsumer s.len).empty (cell ls s src (rawConsumer s.len)) := by
  dsimp only [visit,forIn]
  apply List.forIn'_congr rfl rfl
  exact fun ab mem prior => cell_step src s ls ab mem prior

theorem raw (v : View) (src : ByteArray) (ls : List LoadPages) (s : Span) :
    objectPayload v src ls s = Prod.mk s.len <$> traverse v src ls s (rawConsumer s.len) := by
  rw [plain_raw]
  unfold plain traverse need
  dsimp only
  split
  · simp only [pure_bind]
    have main : ((forIn ((EffectiveCell.cuts ls s).zip ((EffectiveCell.cuts ls s).drop 1))
          (∅ : BlockMap) (originalCell src s ls)) >>= (fun o => pure (s.len,o))) =
        Prod.mk s.len <$> visit ((EffectiveCell.cuts ls s).zip ((EffectiveCell.cuts ls s).drop 1))
          (rawConsumer s.len).empty (cell ls s src (rawConsumer s.len)) := by
      rw [visits,bind_pure_comp]
    cases selected : ls.reverse.find? (fun p => p.fileVA.overlaps s || p.zeroVA.overlaps s) with
    | none => exact main
    | some p => dsimp only; split <;> first | rfl | exact main
  · rfl

theorem raw_blocks (v : View) (src : ByteArray) (ls : List LoadPages) (s : Span) :
    objectPayload v src ls s =
      (fun q => (s.len,q.val)) <$> traverse v src ls s (blockConsumer s.len) := by
  rw [raw,←traverse_hom (forget s.len),Functor.map_map]
end ObjectBlocks
