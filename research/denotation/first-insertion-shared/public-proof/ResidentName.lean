import Editor.DynamicPrefixProof
import Batteries.Tactic.OpenPrivate

open Editor Editor.Header Editor.Dynamic
open private prefix_size queryName from Editor.Dynamic

/-- Names of RUNPATH rows in the elected mapped table, read through the section-named pool. -/
def runpathRows (src : ByteArray) := do
  let pool ← Section.site src ".dynstr".toUTF8
  return nameLines 29 (pool.entry.file.bytes src) (← prefixWords src)

/-- Re-elect both the row and the pool in the predicted bytes. The candidate spelling
    and all geometric premises are read on the original. -/
theorem residentRunpath (q : SourceCut src) (head : q.xs = [])
    (absent : ∀ r ∈ q.ys, r.1 ≠ 29)
    (pool : Section.Site) (owner : Section.site src ".dynstr".toUTF8 = .ok pool)
    (directory : pool.names.stop ≤ (q.pre++q.left).size ∨
      (q.pre++q.left).size+(q.suffix++q.spare).size ≤ pool.names.pos)
    (disjoint : pool.entry.file.stop ≤ (q.pre++q.left).size ∨
      (q.pre++q.left).size+(q.suffix++q.spare).size ≤ pool.entry.file.pos)
    (resident : StringPool.lookup (pool.entry.file.bytes src) index = .ok path)
    (fits : index < 256^(format src).width) (permitted : q.permits (29,index) worlds) :
    insertPrefix src q.table.2 q.site.table.2 q.site.entry (q.xs++q.ys) [(29,index)] worlds q.xs.length =
      .ok (q.output (29,index)) ∧
    runpathRows src = .ok [] ∧ runpathRows (q.output (29,index)) = .ok [.ok path] := by
  have bound := word_bound (format src)
  obtain ⟨original,rows,write⟩ := q.insert (29,index) (by change (29 : Nat) ≠ 0; decide) (by omega) fits
  refine ⟨write worlds permitted,?_⟩
  simp only [head,List.nil_append] at original rows
  have size : (prefixBytes (format src) [(29,index)] q.suffix).size = (q.suffix++q.spare).size := by
    rw [prefix_size,ByteArray.size_append,q.vacancy]
    simp [Nat.add_comm]
  have owner' := Section.site_frame ".dynstr".toUTF8 (q.pre++q.left) (q.suffix++q.spare) _ (q.tail++q.post)
    pool size (q.file ▸ q.free) (q.file ▸ owner) directory
  have bytes := pool.entry.file.bytes_replace (q.pre++q.left) (q.suffix++q.spare) _ (q.tail++q.post) size disjoint
  change Section.site (q.output (29,index)) _ = _ at owner'
  change pool.entry.file.bytes (q.output (29,index)) = _ at bytes
  rw [← q.file] at bytes
  have old : nameLines 29 (pool.entry.file.bytes src) q.ys = [] := by
    simp [nameLines, List.filterMap_eq_nil_iff]
    exact fun a b mem => absent (a,b) mem
  simp only [runpathRows,owner,owner',original,rows,bytes,bind,Except.bind,pure,Except.pure,old]
  change _ ∧ Except.ok (queryName (pool.entry.file.bytes src) index :: nameLines 29 (pool.entry.file.bytes src) q.ys) = _
  simp only [old,queryName,resident,Except.mapError]
  exact ⟨True.intro,True.intro⟩

#print axioms residentRunpath
