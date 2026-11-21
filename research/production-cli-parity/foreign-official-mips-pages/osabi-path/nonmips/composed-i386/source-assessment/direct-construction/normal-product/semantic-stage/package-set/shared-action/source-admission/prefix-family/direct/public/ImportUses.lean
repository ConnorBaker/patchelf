import CaptureRights
open Patchelf Elf CLI ClassView StoredNeeded I386Image I386Insertion DirectRelocations I386Relocations
open ImportPlacement PathVersionNeeds VersionSupport.PoolRecords MappedRequirements
namespace PrefixFamily

def Matched (a : Captured old) (b : Captured new) (addr n : Nat) : Prop :=
  ∃ raw, bytesRead a addr n=.ok raw ∧ bytesRead b addr n=.ok raw

theorem equal_at (a : Captured old) (b : Captured new) (h : Matched a b addr n) :
    ∃ x, equalRead a b addr n=.ok x := by
  obtain ⟨raw,l,r⟩ := h
  unfold bytesRead at l r
  cases ha : a.read addr n with
  | error e => simp [ha,Functor.map,Except.map] at l
  | ok x =>
    cases hb : b.read addr n with
    | error e => simp [hb,Functor.map,Except.map] at r
    | ok y =>
      simp only [ha,hb,Functor.map,Except.map,Except.ok.injEq] at l r
      cases x; cases y
      unfold equalRead
      simp only [ha,hb,granted (r.trans l.symm),bind,Except.bind]
      exact ⟨_,rfl⟩

structure Chains (a : Captured old) (b : Captured new) (raw : ByteArray) where
  base : Nat
  selected : dynamicValue a.x.raw.rows 0x6ffffffe "ambiguous version root" "missing version root"=.ok base
  rootA : Root a.x.raw base
  rootB : Root b.x.raw base
  source : ∃ es, readDemandChain a.x.v old a.x.raw.layers ⟨a.x.raw.pool⟩ base=.ok es ∧
    ∀ e∈es, ∀ s∈e.reads, (base≤s.pos ∧ s.pos%4=0 ∧ s.pos+16≤256^b.x.v.format.word) ∧ Matched a b s.pos 16
  pool : b.x.raw.pool=((StringTable.mk a.x.raw.pool).appendPathBytes raw).bytes

theorem no_fail {P : α → Prop} {xs : List α} {f : ∀ x ∈ xs, Except String (PLift (P x))}
    (eq : allIn xs f=.error e) (each : ∀ x (h : x∈xs), ∃ ret, f x h=.ok ret) : False := by
  obtain ⟨_,got⟩ := all_supplied xs f each
  rw [got] at eq; contradiction

theorem chains_at (a : Captured old) (b : Captured new) (text : ByteArray)
    (f : b.x.v.format=a.x.v.format) (sz : old.size≤new.size) (c : Chains a b text) :
    ∃ x, chains a b text f sz=.ok x := by
  obtain ⟨es,source,rows⟩ := c.source
  unfold chains
  simp only [c.selected,granted c.rootA,granted c.rootB,read_ok source,granted c.pool,bind,Except.bind]
  generalize all : allIn es _ = ret
  cases ret with
  | ok pf => exact ⟨_,rfl⟩
  | error why =>
    exfalso
    apply no_fail all
    intro e he
    generalize inside : allIn e.reads _ = r
    cases r with
    | ok pf => exact ⟨_,rfl⟩
    | error msg =>
      exfalso
      apply no_fail inside
      intro s hs
      obtain ⟨bound,gr⟩ := rows e he s hs
      obtain ⟨_,eq⟩ := equal_at a b gr
      simp only [granted bound,eq]
      exact ⟨_,rfl⟩

end PrefixFamily
#print axioms PrefixFamily.chains_at
