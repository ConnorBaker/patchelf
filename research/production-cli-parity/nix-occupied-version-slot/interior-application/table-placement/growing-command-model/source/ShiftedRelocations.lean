import Relocations
open Patchelf Patchelf.Elf ClassView StoredNeeded
namespace Patchelf.Elf.ResolutionCache.Phases.Relocations
open DirectRelocations
private theorem loop_congr {xs : List α} {b : β} {f g : α → β → Except String (ForInStep β)}
    (h : ∀ x ∈ xs, ∀ z, f x z = g x z) : forIn xs b f = forIn xs b g := by
  induction xs generalizing b with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.forIn_cons,h x (by simp)]
    cases g x b with
    | error e => rfl
    | ok r => cases r with
      | done => rfl
      | yield z => exact ih (fun u hu => h u (by simp [hu]))
private def term (f : Format) (read : Nat → Nat → Except String ByteArray) (rs : Rows) (obs : Observer) (p : Nat × Nat)
    (acc : Array (RelocationTable × Bool)) : Except String (ForInStep (Array (RelocationTable × Bool))) := do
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

private theorem observe_terms (v : View) (bs : ByteArray) (rs : Rows) (obs : Observer) :
    v.observeRelocationRows bs none rs obs = forIn roles #[] (term v.format (v.runtimeBytes none bs) rs obs) := by
  unfold View.observeRelocationRows
  simp (config := {iota := false}) only [bind_pure]
  apply loop_congr
  intro p _ acc
  obtain ⟨tag,len⟩ := p
  have noSites (f : Format) (k : Nat) (r : ByteArray) : relativeSites f none bs k r = pure #[] := rfl
  dsimp (config := {iota := false}) only [term,required,coord]
  simp (config := {iota := false}) only [noSites,pure_bind,Array.map_empty]
  rfl

theorem observe (v w : View) (src dst : ByteArray) (r : Rows)
    (fmt : v.format = w.format)
    (bytes : ∀ a n, Selected r a n → v.runtimeBytes none src a n = w.runtimeBytes none dst a n) :
    v.observeRelocationRows src none r sample = w.observeRelocationRows dst none r sample := by
  rw [observe_terms,observe_terms,fmt]
  apply loop_congr
  intro p hp acc
  obtain ⟨tag,len⟩ := p
  have mem : (tag,len) ∈ roles := hp
  simp only [term]
  cases ha : coord r tag with
  | error e => rfl
  | ok o =>
    cases o with
    | none => rfl
    | some a =>
      cases hs : required r len with
      | error e => rfl
      | ok n =>
        by_cases zero : n = 0
        · simp [zero,bind,Except.bind]
        · simp only [bind,Except.bind]
          rw [bytes a n ⟨(tag,len),mem,ha,hs,zero⟩]
end Patchelf.Elf.ResolutionCache.Phases.Relocations
