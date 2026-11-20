import Relocations
import Patchelf.Elf.RuntimeNameCounts
namespace Patchelf.Elf.ClassView.GrowingVersionUses
open DirectRelocations
private theorem loop_congr {xs : List α} {b : β} {f g : α → β → Except String (ForInStep β)}
    (h : ∀ x ∈ xs, ∀ z, f x z = g x z) : forIn xs b f = forIn xs b g := by
  induction xs generalizing b with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.forIn_cons,h x (by simp)]
    cases g x b with
    | error _ => rfl
    | ok r =>
      cases r with
      | done => rfl
      | yield z => exact ih (fun u hu => h u (by simp [hu]))

private def term (f : Format) (read : Nat → Nat → Except String ByteArray) (rs : Rows) (obs : Format → Nat → RelocationTable → Array InitialWord → α) (p : Nat × Nat)
    (acc : Array α) : Except String (ForInStep (Array α)) := do
  let (tag,lenTag) := p
  let some addr ← coord rs tag | return .yield acc
  let size ← required rs lenTag
  let kind ← if tag == 23 then required rs 20 else pure tag
  need (tag != 23 || kind == 7 || kind == 17) "unknown PLT relocation encoding"
  -- RELR packs an address or a bitmap into one word. REL has two words
  -- and RELA also carries its explicit addend.
  let stride := f.word * (if kind == 36 then 1 else if kind == 7 then 3 else 2)
  let entry ← coord rs (if kind == 36 then 37 else if kind == 7 then 9 else 19)
  let count ← if tag == 23 || tag == 36 then pure none else coord rs (if kind == 7 then 0x6ffffff9 else 0x6ffffffa)
  need (entry.all (· == stride) && size % stride == 0 && count.all (· ≤ size/stride))
    "invalid runtime relocation extent"
  let records ← if size == 0 then pure ByteArray.empty else read addr size
  if kind == 36 then
    need (entry == some f.word && (size == 0 || f.read records 0 f.word % 2 == 0))
      "RELR needs a native word entry size and an initial address"
  return .yield (acc.push (obs f addr ⟨tag,kind,entry,count,records,#[]⟩ #[]))

private theorem observe_terms (v : View) (bs : ByteArray) (world : Option (List LoadPages)) (rs : Rows) (obs : Format → Nat → RelocationTable → Array InitialWord → α) :
    v.observeRelocationRows bs world rs obs false = forIn roles #[] (term v.format (v.runtimeBytes world bs) rs obs) := by
  unfold View.observeRelocationRows
  simp (config := {iota := false}) only [bind_pure]
  apply loop_congr
  intro p _ acc
  obtain ⟨tag,len⟩ := p
  dsimp (config := {iota := false}) only [term,required,coord]
  simp (config := {iota := false}) only [Bool.false_eq_true,ite_false,pure_bind,Array.map_empty]
  dsimp only [View.observeRelocationRows.match_3,term.match_4]
  rfl

theorem observe_eq (v w : View) (src dst : ByteArray) (world next : Option (List LoadPages)) (format : v.format=w.format) (r s : Rows) (obs : Format → Nat → RelocationTable → Array InitialWord → α)
    (coords : ∀ k ∈ tags, coord r k = coord s k)
    (bytes : ∀ a n, Selected r a n → v.runtimeBytes world src a n = w.runtimeBytes next dst a n) :
    v.observeRelocationRows src world r obs false = w.observeRelocationRows dst next s obs false := by
  refine (observe_terms v src world r obs).trans (Eq.trans ?_ (observe_terms w dst next s obs).symm)
  rw [format]
  apply loop_congr
  intro p hp acc
  obtain ⟨tag,len⟩ := p
  have mem : (tag,len) ∈ roles := hp
  have h1 : tag ∈ tags := by simp [roles] at mem; rcases mem with h|h|h|h <;> obtain ⟨rfl,rfl⟩ := h <;> decide
  have h2 : len ∈ tags := by simp [roles] at mem; rcases mem with h|h|h|h <;> obtain ⟨rfl,rfl⟩ := h <;> decide
  have extras (k : Nat) : (if k == 36 then 37 else if k == 7 then 9 else 19) ∈ tags := by
    split <;> first | decide | split <;> decide
  have counts (k : Nat) : (if k == 7 then 0x6ffffff9 else 0x6ffffffa) ∈ tags := by split <;> decide
  have req (k) (mem : k ∈ tags) : required s k = required r k := by simp only [required,coords k mem]
  simp only [term,← coords _ h1,req _ h2,req 20 (by decide),← coords _ (extras _),← coords _ (counts _)]
  cases ha : coord r tag with
  | error e => simp only [bind,Except.bind]
  | ok a =>
    cases a with
    | none => simp only [bind,Except.bind]
    | some a =>
      cases hn : required r len with
      | error e => simp only [bind,Except.bind]
      | ok n =>
        by_cases nz : n = 0
        · simp [nz,bind,Except.bind]
        · simp only [bind,Except.bind]
          rw [bytes a n ⟨(tag,len),mem,ha,hn,nz⟩]

end Patchelf.Elf.ClassView.GrowingVersionUses
