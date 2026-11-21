import ImportTableRights
import SymbolPrefixNames
import ImportCommand
open Patchelf Elf CLI ClassView StoredNeeded I386Image I386Insertion DirectRelocations I386Relocations
open ImportPlacement
namespace PrefixFamily
abbrev usesOf (f : Format) (pair : Pair) :=
  (pair.sampled.map (fun t => i386ImportUses f t.1)).flatten
abbrev roleOf (c : PathNameRole) (uses : Array (Nat × Nat × Nat)) :=
  {c with symbols := #[], strings := #[], uses := uses}
abbrev bytesRead (c : Captured b) (a n : Nat) := Subtype.val <$> c.read a n

theorem capture_at (c : Context b) (pair : Pair) (sel : pair.Selected c.role.rows) (word : c.v.format.word=4)
    (fmt : pair.plain.size≠0 ∧ pair.plain.size%8=0 ∧ pair.jumps.size≠0 ∧ pair.jumps.size%8=0)
    (ra : ∃ x,c.read pair.rel pair.plain.size=.ok x ∧ x.val=pair.plain)
    (rb : ∃ x,c.read pair.plt pair.jumps.size=.ok x ∧ x.val=pair.jumps)
    (used : (usesOf c.v.format pair).isEmpty=false)
    (sym : dynamicValue c.role.rows 6 "ambiguous SYMTAB" "missing SYMTAB"=.ok addr)
    (ent : dynamicValue c.role.rows 11 "ambiguous SYMENT" "missing SYMENT"=.ok c.v.format.symbol.size)
    (size : useCount (usesOf c.v.format pair)*c.v.format.symbol.size≤c.size)
    (tableRead : ∃ x,c.read addr (useCount (usesOf c.v.format pair)*c.v.format.symbol.size)=.ok x ∧ x.val=data)
    (oldNames : StoredRunpath.names c.v.format data c.role.pool=.ok names)
    (version : c.role.rows.any (·.1 == 0x6ffffff0)=true) :
    ∃ x, c.capture=.ok (.inr x) ∧ x.x.v=c.v ∧ x.x.raw=roleOf c.role (usesOf c.v.format pair) ∧
      x.x.names=names ∧ ∀ a n, bytesRead x a n = Subtype.val <$> c.read a n := by
  obtain ⟨⟨ts,ht⟩,rows,et⟩ := importTables c.read pair sel word fmt ra rb
  change ts=pair.sampled.map _ at et; subst ts
  obtain ⟨⟨raw,hr⟩,rs,e⟩ := tableRead; change raw=data at e; subst raw
  unfold Context.capture
  simp only [rows,granted used,read_ok sym,read_ok ent,granted (And.intro rfl size),rs,read_ok oldNames,
    version,Bool.true_eq_false,reduceDIte,bind,Except.bind,pure,Except.pure]
  exact ⟨_,rfl,rfl,rfl,rfl,fun _ _ => rfl⟩
end PrefixFamily
#print axioms PrefixFamily.capture_at
