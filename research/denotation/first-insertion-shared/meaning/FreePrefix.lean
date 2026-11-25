import Editor.Dynamic
import Batteries.Tactic.OpenPrivate
import Std.WP
open Std.WP Lean.Order
set_option experimental.vcgen true
open Editor Header Dynamic
namespace PrefixSpace

private theorem union_above {n : Nat} {xs : List Area}
    (clear : ∀ r ∈ xs, r.len = 0 ∨ n ≤ r.pos) :
    ∀ r ∈ unionAreas xs, n ≤ r.pos := by
  have current {pre post : List Area} {r : Area}
      (split : xs.mergeSort (fun a b => a.pos ≤ b.pos) = pre ++ r :: post) :=
    clear r ((List.mem_mergeSort (le := fun a b => a.pos ≤ b.pos)).mp (by rw [split]; simp))
  generalize h : unionAreas xs = result
  apply Id.of_run_eq_wp h
  vcgen [unionAreas] invariants
  · fun _ _ acc => ∀ r ∈ acc, n ≤ r.pos
  all_goals grind

/-- A free window in original file coordinates incurs no backward displacement in beforeLoad. -/
theorem clearPrefix (ranges : List Area) (pos len align : Nat)
    (free : ∀ r ∈ ranges, r.overlaps ⟨pos,len⟩ = false) :
    firstFree (unionAreas (ranges.map fun r =>
      ⟨pos+len-r.stop,(pos+len-r.pos)-(pos+len-r.stop)⟩)) 0 align len = 0 := by
  have above := union_above (n := len) (xs := ranges.map fun r =>
      ⟨pos+len-r.stop,(pos+len-r.pos)-(pos+len-r.stop)⟩) (by
    intro r member
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp member
    have h := free s hs
    have disjoint : ¬(0 < s.len ∧ 0 < len ∧ s.pos < pos+len ∧ pos < s.pos+s.len) := by
      rintro ⟨h1,h2,h3,h4⟩
      simp [Area.overlaps,Area.stop,h1,h2,h3,h4] at h
    simp only [Area.stop]
    omega)
  generalize h : unionAreas _ = occupied at *
  clear free h ranges pos
  have aligned : (max 1 align - 1) / max 1 align = 0 := Nat.div_eq_of_lt (by omega)
  simp only [firstFree,Nat.zero_add,aligned,Nat.zero_mul]
  induction occupied with
  | nil => rfl
  | cons a rest ih =>
    have ha := above a List.mem_cons_self
    have h : a.overlaps ⟨0,len⟩ = false := by simp [Area.overlaps,Area.stop]; omega
    simp only [List.foldl_cons,h,Bool.false_eq_true,↓reduceIte]
    exact ih fun s hs => above s (List.mem_cons_of_mem _ hs)

open private Image image Image.ps Image.ss Image.dynamic Image.metadata Image.placementReads backing beforeLoad sourcePages from Editor.Dynamic

/-- Resources at the nearest aligned window in the original file and supported loader views. -/
abbrev Fits (ps : Array Entry) (occupied : List Area) (worlds : List Nat) (l : Entry)
    (alignment len physical limit : Nat) : Prop :=
  let a := max 1 alignment
  let pos := (l.file.pos-len)/a*a
  let gap := l.file.pos-pos
  let va := l.va-gap
  len ≤ l.file.pos ∧ 4096 ∈ worlds ∧ gap ≤ min l.va physical ∧ gap+l.extent < limit ∧ va%a = 0 ∧
    (∀ r ∈ occupied, r.overlaps ⟨pos,len⟩ = false) ∧
    (∀ q ∈ worlds, va/q = l.va/q ∧ pos/q = l.file.pos/q ∧
      filePagesWith ps q (fun flags => flags &&& 4 != 0) pos va len = true) ∧
    (∀ p ∈ ps.toList, p.kind = 1 → p.base ≠ l.base →
      p.file.overlaps ⟨pos,gap⟩ = false ∧ (Area.mk p.va p.extent).overlaps ⟨va,gap⟩ = false)

/-- The source resources construct a placement in the real table mover. -/
theorem beforeLoad_at {v : Image} {src payload : ByteArray} {spans : List Area} {worlds : List Nat}
    (back : backing (Image.ps v) (Image.dynamic v) = .ok l)
    (physical : (format src).read src (l.base+(format src).physical) (format src).width = .ok pa)
    (available : Fits (Image.ps v) (Image.metadata v ++ spans) worlds l
      (Image.dynamic v).alignment payload.size pa (format src).limit) :
    let a := max 1 (Image.dynamic v).alignment
    let pos := (l.file.pos-payload.size)/a*a
    ∃ writes, beforeLoad v src payload spans worlds = some (pos,l.va-(l.file.pos-pos),writes) := by
  intro a pos
  let gap := l.file.pos-pos
  let va := l.va-gap
  obtain ⟨room,host,bounds,limit,aligned,free,mapped,separate⟩ := available
  change ∀ r ∈ (Image.metadata v ++ spans), r.overlaps ⟨pos,payload.size⟩ = false at free
  have shift := clearPrefix _ _ _ a free
  have size : payload.size ≤ gap := by
    have hp : pos ≤ l.file.pos-payload.size := Nat.div_mul_le_self _ _
    dsimp [gap]; omega
  have pages : worlds.all (fun q => va/q == l.va/q && pos/q == l.file.pos/q &&
      filePagesWith (Image.ps v) q (fun flags => flags &&& 4 != 0) pos va payload.size) := by
    simpa only [List.all_eq_true,Bool.and_eq_true,beq_iff_eq,and_assoc] using mapped
  have others : (Image.ps v).all (fun p => p.kind != 1 || p.base == l.base ||
      !(p.file.overlaps ⟨pos,gap⟩ || (Area.mk p.va p.extent).overlaps ⟨va,gap⟩)) := by
    rw [← Array.all_toList]
    apply List.all_eq_true.mpr
    intro p hp
    have h := separate p hp
    dsimp only [va,gap,pos,a]
    simp only [Bool.or_eq_true,Bool.not_eq_true',Bool.or_eq_false_iff,bne_iff_ne,beq_iff_eq]
    grind
  have virtualRoom := Nat.le_trans bounds (Nat.min_le_left ..)
  have physicalRoom := Nat.le_trans bounds (Nat.min_le_right ..)
  dsimp only [va,gap,pos,a] at shift size virtualRoom physicalRoom limit aligned pages others
  simp only [beforeLoad,back,Except.toOption,pure,bind,Option.bind,shift,Nat.sub_zero,physical]
  rw [others]
  simp [guard,size,virtualRoom,physicalRoom,limit,aligned,host,pages,pos,a]

/-- Original source spans and the proposed first-number or path table length on AArch64. -/
def inspect (src : ByteArray) : Except String (Nat × Nat × Bool × Bool × Option Nat) := do
  let v ← image src
  let d := Image.dynamic v
  let l ← backing (Image.ps v) d
  let (_,seen) ← Image.placementReads v src
  let spans := seen ++ ((Image.ss v).toList.filter (·.kind != 8)).map (·.file)
  let payload := prefixBytes (format src) [(flags1,nodeflib)] (d.file.bytes src)
  let a := max 1 d.alignment
  let pos := (l.file.pos-payload.size)/a*a
  let clear := ((Image.metadata v) ++ spans).all fun s => !s.overlaps ⟨pos,payload.size⟩
  let f := format src
  let pa ← f.read src (l.base+f.physical) f.width
  let pages := sourcePages (Image.ps v) none
  let fits := decide (Fits (Image.ps v) (Image.metadata v ++ spans) pages l d.alignment payload.size pa f.limit)
  let loc := beforeLoad v src payload spans pages
  return (pos,payload.size,clear,fits,loc.map Prod.fst)
end PrefixSpace

def main (args : List String) : IO Unit := do
  for file in args do
    IO.println (repr (← IO.ofExcept (PrefixSpace.inspect (← IO.FS.readBinFile file))))
