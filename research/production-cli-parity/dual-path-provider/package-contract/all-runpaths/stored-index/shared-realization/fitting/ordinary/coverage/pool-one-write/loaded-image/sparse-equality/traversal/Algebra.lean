import Traverse
import EffectiveCell
open Patchelf Elf ClassView

namespace ObjectBlocks
structure Consumer (n : Nat) (σ : Type) where
  empty : σ
  assign (k pos : Nat) (part : ByteArray) (fits : pos+part.size ≤ width n k)
    (nonzero : part.data.all (· == 0) = false) (prior : σ) : σ

def paint (s : Span) (file : ByteArray) {a b : Nat} (off : Nat)
    (ha : s.pos ≤ a ∧ a ≤ s.pos+s.len) (hb : s.pos ≤ b ∧ b ≤ s.pos+s.len)
    (act : Consumer s.len σ) (acc : σ) : Except String σ :=
  let first := a-s.pos
  let stop := first+min (b-a) (file.size-off)
  visit [first/4096:(stop+4095)/4096] acc fun k hk acc => Id.run do
    let base := k*4096
    let lo := max first base
    let hi := min stop (base+4096)
    let part := file.extract (off+(lo-first)) (off+(hi-first))
    if hz : part.data.all (· == 0) then return .ok acc else
      have fits : lo-base+part.size ≤ width s.len k := by
        dsimp [part,lo,hi,first,stop,base,width] at *
        rw [ByteArray.size_extract]
        obtain ⟨low,_,_⟩ := hk
        change (a-s.pos)/4096 ≤ k at low
        omega
      return .ok (act.assign k (lo-base) part fits (Bool.eq_false_iff.mpr hz) acc)

def cell (ls : List LoadPages) (s : Span) (file : ByteArray) (act : Consumer s.len σ)
    (cell : Nat × Nat) (hc : cell ∈ (EffectiveCell.cuts ls s).zip ((EffectiveCell.cuts ls s).drop 1))
    (acc : σ) : Except String σ := do
  let (a,b) := cell
  if a == b then return acc
  match initialByte ls a with
  | .missing => throw "inaccessible i386 relocation memory"
  | .zero => return acc
  | .file off =>
    need (off+(b-a) ≤ Layout.roundUp file.size 4096) "i386 mapping extends past its backing file"
    have ends (x : Nat) (h : x ∈ EffectiveCell.cuts ls s) : s.pos ≤ x ∧ x ≤ s.pos+s.len := by
      exact EffectiveCell.members h
    paint s file off (ends a (List.of_mem_zip hc).1) (ends b (List.mem_of_mem_drop (List.of_mem_zip hc).2)) act acc

def traverse (v : View) (src : ByteArray) (ls : List LoadPages) (s : Span) (act : Consumer s.len σ) :
    Except String σ := do
  let stop := s.pos+s.len
  need (stop ≤ 256^v.format.word) "object extent exceeds address space"
  if let some page := ls.reverse.find? fun p => p.fileVA.overlaps s || p.zeroVA.overlaps s then
    if page.readable && page.zeroVA.pos ≤ s.pos && stop ≤ page.zeroVA.pos+page.zeroVA.len then
      return act.empty
  let cuts := EffectiveCell.cuts ls s
  visit (cuts.zip (cuts.drop 1)) act.empty (cell ls s src act)

def blockConsumer (n : Nat) : Consumer n {m : Std.ExtHashMap Nat ByteArray // Normal (n,m)} where
  empty := ⟨∅, empty_normal _⟩
  assign k pos part fits nz prior := ⟨(put (n,prior.val) k pos part).2, put_normal prior.property fits nz⟩

structure Hom (a : Consumer n σ) (b : Consumer n τ) (f : σ → τ) : Prop where
  empty : f a.empty = b.empty
  assign : ∀ k pos part h z x, f (a.assign k pos part h z x) = b.assign k pos part h z (f x)

theorem paint_hom {u : Consumer s.len σ} {w : Consumer s.len τ} {f : σ → τ} (h : Hom u w f)
    (file : ByteArray) (off : Nat) (ha : s.pos ≤ a ∧ a ≤ s.pos+s.len) (hb : s.pos ≤ b ∧ b ≤ s.pos+s.len)
    (acc : σ) : f <$> paint s file off ha hb u acc = paint s file off ha hb w (f acc) := by
  apply visit_range
  intro k hk x
  dsimp only [Id.run]
  split
  · rfl
  · exact congrArg Except.ok (h.assign ..)

theorem cell_hom {u : Consumer s.len σ} {w : Consumer s.len τ} {f : σ → τ} (h : Hom u w f)
    (file : ByteArray) (ls : List LoadPages) (ab : Nat × Nat) (mem) (acc : σ) :
    f <$> cell ls s file u ab mem acc = cell ls s file w ab mem (f acc) := by
  rcases ab with ⟨a,b⟩
  unfold cell
  dsimp only
  split
  · rfl
  · split <;> first | rfl | (unfold need; split <;> first | rfl | exact paint_hom h file _ (EffectiveCell.members (List.of_mem_zip mem).1) (EffectiveCell.members (List.mem_of_mem_drop (List.of_mem_zip mem).2)) acc)

theorem traverse_hom {u : Consumer s.len σ} {w : Consumer s.len τ} {f : σ → τ} (h : Hom u w f)
    (v : View) (file : ByteArray) (ls : List LoadPages) :
    f <$> traverse v file ls s u = traverse v file ls s w := by
  unfold traverse need
  dsimp only
  split
  · simp only [pure_bind]
    repeat first | split | exact congrArg Except.ok h.empty | (rw [← h.empty]; apply visit_list; exact fun _ _ _ => cell_hom h ..)
  · rfl

def atByte (n i : Nat) : Consumer n UInt8 where
  empty := 0
  assign k pos part _ _ prior :=
    if i/4096 == k && pos ≤ i%4096 && i%4096 < pos+part.size then part[i%4096-pos]?.getD 0 else prior

theorem projectByte (hi : i < n) : Hom (blockConsumer n) (atByte n i)
    (fun a => (value (n,a.val) i).getD 0) where
  empty := by
    simp [blockConsumer,atByte,value,block,zeros,getElem?_def]
    split <;> simp [ByteArray.getElem_eq_getElem_data]
  assign := by
    intro k pos part fits nz prior
    change ((block (put (n,prior.val) k pos part) (i/4096))[i%4096]?).getD 0 = _
    by_cases key : i/4096 = k
    · have j : i%4096 < width n k := by unfold width; omega
      rw [key,put_read prior.property fits j]
      simp only [atByte,key,beq_self_eq_true,Bool.true_and,value]
      split <;> simp_all <;> omega
    · rw [put_other _ _ _ _ key]
      simp [atByte,key,value]

theorem projected (v : View) (src : ByteArray) (ls : List LoadPages) (s : Span) (i : Nat) (hi : i < s.len) :
    (fun (p : {m : Std.ExtHashMap Nat ByteArray // Normal (s.len,m)}) => (value (s.len,p.val) i).getD 0)
      <$> traverse v src ls s (blockConsumer s.len) = traverse v src ls s (atByte s.len i) :=
  traverse_hom (projectByte hi) v src ls

end ObjectBlocks
