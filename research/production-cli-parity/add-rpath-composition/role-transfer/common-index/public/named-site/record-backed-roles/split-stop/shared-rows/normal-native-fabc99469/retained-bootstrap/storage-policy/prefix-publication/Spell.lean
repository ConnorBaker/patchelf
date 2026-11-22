import DeclaredAdd
open Patchelf Elf ClassView StoredNeeded EarlierRoot PoolAppend
namespace PrefixAdd
deriving instance LawfulBEq for Span
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq
abbrev Goal (q : Offer src text) := ∃ v refs, view src=.ok v ∧ v.stringRoles src=.ok refs ∧
    q.vf.stringRoles (emit src q.ws)=.ok (refs.map (update text))

/-- Append a missing tag or replace the last active row. The changed numeric operands at DT_STRTAB and DT_STRSZ never supply names.
    A future table and pool are accepted only at widths and byte values supplied by original assignments. -/
def spelled (q : Offer src text) : Except String (PLift (Goal q)) := do
  let ⟨v,hv⟩ ← marked (view src)
  let ⟨refs,original⟩ ← marked (v.stringRoles src)
  let t ← v.section src ".dynamic"
  let s ← v.section src ".dynstr"
  let active ← v.format.rows src t.file
  let rs := if active.back?.any (fun r => pathTag r.1) then active.pop else active
  let old := s.file.bytes src
  let ⟨names,seen⟩ ← marked (refStrings old rs)
  let ⟨clean⟩ ← needProof (refs.map (update text)=[names.push (29,text),names.push (29,text)] ∧
    InterpSection.visible text=text) "requires common original append requests and a literal operand"
  let a ← uniqueIndex rs (·.1==5) "dynamic STRTAB"
  let b ← uniqueIndex rs (·.1==10) "dynamic STRSZ"
  let pool ← q.vf.section src ".dynstr"
  let extended := old++text.push 0
  let next := (I386Insertion.valueAt (I386Insertion.valueAt rs a pool.addr) b extended.size).push (29,old.size)
  let ⟨support⟩ ← needProof (∀ i : Fin rs.size, stringRefTag rs[i].1=true → i.val≠a ∧ i.val≠b) "coordinate is a name operand"
  let p ← pair q next
  let ⟨word⟩ ← needProof ((p.pool.file,extended) ∈ q.ws ∧ Licensed src q.ws [] ∧ p.rows=next) "complete pool assignment or independent DYNAMIC differs"
  return ⟨by
    have refsAt := appendReferences stringRefTag old text rs a b pool.addr extended.size 29 (by decide) support seen
    have bytes := emit_word word.2.1 word.1
    rw [clean.2] at refsAt
    have now := roles q p (by rw [bytes,word.2.2]; exact refsAt)
    refine ⟨v,refs,hv,original,?_⟩
    simpa only [clean.1] using now⟩
end PrefixAdd
