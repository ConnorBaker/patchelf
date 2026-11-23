import PoolFile
namespace WindowFile
open Editor Header Dynamic

private def byte (r : Reads) (i : Nat) := (r.read i (i+1)).data[0]?

private theorem byte_original (b : ByteArray) (i : Nat) : byte (original b) i = b[i]? := by
  simp only [byte,original,ByteArray.data_extract,Array.getElem?_extract,Nat.add_zero]
  by_cases h : i < b.size
  · have k : 0 < min (i+1) b.data.size - i := by change 0 < min (i+1) b.size - i; omega
    simp only [k,if_true,getElem?_pos b i h,getElem?_pos b.data i h]; rfl
  · have k : ¬0 < min (i+1) b.data.size - i := by change ¬0 < min (i+1) b.size - i; omega
    simp only [k,if_false,getElem?_neg b i h]

private def indices (r : Reads) :=
  nameInputs ⟨byte r 4 == some 2,byte r 5 == some 2⟩ r.len r.read (byte r)

private theorem read_original (b : ByteArray) : Dynamic.read b = (do
    let (a,rows) ← indices (original b); readIndices (a.bytes b) rows) := by
  simp only [indices,original,read_inputs,←byte_original,Header.format]

private theorem spell {a b : ByteArray} {ks ns}
    (holds : ∀ {i n}, StringPool.lookup a i = .ok n → StringPool.lookup b i = .ok n)
    (old : readIndices a ks = .ok ns) : readIndices b ks = .ok ns := by
  induction ks generalizing ns with
  | nil => exact old
  | cons k ks ih =>
    rcases k with ⟨tag,i⟩
    cases h : StringPool.lookup a i with
    | error _ => simp [readIndices,List.mapM_cons,h,bind,Except.bind] at old
    | ok s =>
      cases rest : readIndices a ks with
      | error e => simp only [readIndices,List.mapM_cons,h,bind,Except.bind,pure,Except.pure] at old rest; rw [rest] at old; cases old
      | ok ss =>
        have same := ih rest
        unfold readIndices at same rest old ⊢
        rw [List.mapM_cons] at old ⊢
        simp only [h,holds h,bind,Except.bind,pure,Except.pure] at old ⊢
        simp only [bind,Except.bind,pure,Except.pure] at rest same
        rw [same]; rw [rest] at old; exact old

/-- The physical pool proof and both actual DYNAMIC owners agree. The remaining
    structural comparison enrolls role/index pairs but never tests a target name. -/
def observed (src lead : ByteArray) {old name : ByteArray} (p : StringPool.Choice old name)
    (tag pos : Nat) (before after : Writes) : Except String (PLift (∃ ns, Dynamic.read src = .ok ns ∧
      Dynamic.read (emit src (before ++ (pos,lead++p.bytes)::after)) = .ok ((tag,name)::ns))) := do
  let ws := before ++ (pos,lead++p.bytes)::after
  let f := ws.foldl put (original src)
  let ⟨(base,ks),hb⟩ ← MonadAttach.attach (m := ExceptT String Id) (indices (original src))
  if ho : base.bytes src = old then
    let ⟨ns,hs⟩ ← MonadAttach.attach (m := ExceptT String Id) (readIndices old ks)
    let r ← atPool src lead p pos before after
    let ⟨(dst,ys),hf⟩ ← MonadAttach.attach (m := ExceptT String Id) (indices f)
    if h : dst.pos = r.site.entry.file.pos ∧ dst.len = r.site.entry.file.len ∧ ys = (tag,p.index)::ks then
      return (by
       have ae : dst = r.site.entry.file := by cases dst; cases e : r.site.entry.file; simp_all
       change indices (original src) = .ok _ at hb
       change indices f = .ok _ at hf
       have eq : f = original (emit src ws) := fold_original src ws
       rw [eq] at hf
       have reads := spell r.retained hs
       exact ⟨ns,by rw [read_original,hb]; change readIndices (base.bytes src) ks = .ok ns; rw [ho]; exact hs,by
         change Dynamic.read (emit src ws) = _
         rw [read_original,hf]; change readIndices (dst.bytes _) ys = _
         rw [ae,h.2.2]; unfold readIndices at reads ⊢
         have head : StringPool.lookup (r.site.entry.file.bytes (emit src ws)) p.index = .ok name := r.requested
         dsimp only [← show (before ++ (pos,lead++p.bytes)::after) = ws from rfl] at reads
         rw [List.mapM_cons]; simp only [head,bind,Except.bind,pure,Except.pure]
         simp only [bind,Except.bind,pure,Except.pure] at reads; rw [reads]⟩)
  throw "scheduled DYNAMIC inputs differ from the enrolled original indices"
end WindowFile
