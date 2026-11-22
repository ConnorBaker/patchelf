import Election
import ReadyWords
import RejectSource
open Patchelf Elf CLI ClassView MappedPathSet StoredNeeded RoleAppend
namespace StoredReadIndex
private theorem noBind {x : Except ε α} {f : α → Except ε β} (h : ∀ a, ∀ y, f a ≠ .ok y) : ∀ y, x >>= f ≠ .ok y := by
  cases x with | error => intro _ e; contradiction | ok a => exact h a

private theorem opened {x : Except ε α} {k : α → Except ε β} (h : x >>= k = .ok v) :
    ∃ a, x = .ok a ∧ k a = .ok v := by
  cases x with | error => contradiction | ok a => exact ⟨a,rfl,h⟩

theorem noMeaning (bad : retainChanged src out ≠ .ok ()) :
    ∀ y, acceptMeaning src out s t wanted ≠ .ok y := by
  intro y h
  unfold acceptMeaning at h
  obtain ⟨_,_,h⟩ := opened h
  obtain ⟨_,_,h⟩ := opened h
  obtain ⟨_,ex,_⟩ := opened h
  exact bad ex

theorem deniedPost (prepared : pathOrNeededBytes a opts src raw=.ok (raw,none))
    (bad : retainChanged src raw ≠ .ok ()) : ∀ y, post a opts src e s arg named raw ≠ .ok y := by
  unfold post
  change ∀ y, (pathOrNeededBytes a opts src raw >>= _) ≠ .ok y
  rw [prepared]
  change ∀ y, ((validateBytes raw).mapError (fun err => err.message) >>= _) ≠ .ok y
  apply noBind; intro
  change ∀ y, (pathNameSource raw >>= _) ≠ .ok y
  apply noBind; intro fresh
  cases fresh with
  | none => intro _ h; contradiction
  | some fresh =>
    apply noBind; intro
    intro y h
    obtain ⟨_,fail,_⟩ := opened h
    exact noMeaning bad _ fail
structure Denied (src arg : ByteArray) (p : Plan) (goals : Array ByteArray) where
  words : Words
  first : storedFromPlan src arg p goals = .ok (emit src words)
  refuses : ∀ dest file opts e s named y,
    post (args arg dest file) opts src e s arg named (emit src words) ≠ .ok y

def priorFromOriginal (src arg : ByteArray) (p : Plan) (goals : Array ByteArray) (ordinal : Nat := 0) :
    Except String (Denied src arg p goals) := do
  let ⟨num⟩ ← RoleAppend.check (goals.size=p.sites.size) "missing role spelling"
  let some ⟨head,first⟩ := p.sites[0]?.attach | throw "missing path index"
  let ⟨some (picked,ws),chosen⟩ ← marked (planPathIndices p.format src arg p.sites (fun _ => true) p.fixed p.reads goals)
    | throw "no incumbent stored word"
  let ⟨v,hv⟩ ← marked (view src)
  let ⟨f,hf⟩ ← marked (identify src)
  let ⟨fr⟩ ← RoleAppend.check (Licensed src ws (DormantFrame.footprint src f)) "view footprint"
  let ⟨kept⟩ ← RetainedDirect.original src ws v hv ((DormantFrame.view_emit_footprint _ _ _ hf fr).trans hv)
  let ⟨hdr⟩ ← RoleAppend.check (src[4]?=some 2 ∧ src[5]?=some 1 ∧ src[18]?=some 183 ∧ Licensed src ws [⟨4,1⟩]) "AArch64 identification"
  let ⟨bad⟩ ← rejectAt src arg ws ordinal
  return ⟨ws,by
    simp [storedFromPlan,num,first,assignPathIndices,chosen,kept.1,need,bind,Except.bind,pure,Except.pure],
    fun dest file opts _ _ _ => deniedPost (readyWords ws kept dest file opts hdr.1 hdr.2.1 hdr.2.2.1 hdr.2.2.2) bad⟩
end StoredReadIndex
#print axioms StoredReadIndex.priorFromOriginal
