import ImportUses
open Patchelf Elf CLI ClassView StoredNeeded I386Image I386Insertion DirectRelocations I386Relocations
open ImportPlacement PathVersionNeeds VersionSupport.PoolRecords
namespace PrefixFamily
structure ImportSites (a : Captured old) (b : Captured new) (text : ByteArray) where
  format : b.x.v.format=a.x.v.format
  selectors : a.x.named.symbols=b.x.named.symbols ∧ a.x.named.uses=b.x.named.uses ∧
    PathVersionNeeds.roots a.x.named=PathVersionNeeds.roots b.x.named
  sym : Nat
  ver : Nat
  table : dynamicValue (PathVersionNeeds.roots a.x.named) 6 "ambiguous import coordinate" "missing import coordinate"=.ok sym
  versions : dynamicValue (PathVersionNeeds.roots a.x.named) 0x6ffffff0 "ambiguous import coordinate" "missing import coordinate"=.ok ver
  cells : ∀ u∈a.x.named.uses, Matched a b (sym+u.2.2*a.x.v.format.symbol.size) a.x.v.format.symbol.size ∧ Matched a b (ver+u.2.2*2) 2
  defs : a.x.named.rows.filter (·.1 == 0x6ffffffc)=#[] ∧ b.x.named.rows.filter (·.1 == 0x6ffffffc)=#[]
  observed : ∃ d u, PathVersionNeeds.role old a.x.v a.x.raw=.ok d ∧ roleImports old a.x.v a.x.named d=.ok u
  chain : Chains a b text

theorem same_at (a : Captured old) (b : Captured new) (text : ByteArray) (larger : old.size≤new.size)
    (r : ImportSites a b text) : ∃ x, same a b text larger=.ok x := by
  obtain ⟨d,u,rd,ru⟩ := r.observed
  obtain ⟨chain,hc⟩ := chains_at a b text r.format larger r.chain
  unfold same
  simp only [granted r.format,granted r.selectors,read_ok r.table,read_ok r.versions,bind,Except.bind]
  generalize eq : allIn a.x.named.uses.toList _ = res
  cases res with
  | ok cells =>
    simp only [granted r.defs,read_ok rd,read_ok ru,hc]
    exact ⟨_,rfl⟩
  | error why =>
    exfalso
    apply no_fail eq
    intro u hu
    obtain ⟨hs,hv⟩ := r.cells u (by simpa only [Array.mem_toList_iff] using hu)
    obtain ⟨_,sym⟩ := equal_at a b hs
    obtain ⟨_,ver⟩ := equal_at a b hv
    simp only [sym,ver]
    exact ⟨_,rfl⟩
end PrefixFamily
#print axioms PrefixFamily.same_at
