import Publication
import WordResources
open Patchelf Elf CLI ClassView OrderedAdd StoredNeeded I386Image
namespace CompiledDependencies
set_option smartUnfolding false
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq
def keepCursor (name : ByteArray) (before : List (Nat × ByteArray)) (r : Nat × Nat) : Except String Bool :=
  if r.1==1 then match (before.lookup r.2).elim (.error "invalid cursor dependency") Except.ok with
    | .error why => .error why
    | .ok b => .ok ((edit name).change b).isSome
  else .ok true

theorem witness (h : a=Except.ok (ε:=String) b) : getRead a=.ok ⟨b,h⟩ := by subst a; rfl
theorem cursor_after (src mid name : ByteArray) (v old : View) (ls os : List LoadPages) (q span : Span)
    (rows : Array Row) (before : List (Nat × ByteArray)) (reads midReads : List (List ByteArray))
    (dyn : ClassView.Section) (words : Words)
    (elect : dependencyCursor src=some q) (read : dependencyReadings src q=.ok reads)
    (seen : dependencyReadings mid q=.ok midReads) (stale : midReads≠reads.map (edit name).apply)
    (parsed : view mid=.ok v) (pages : v.i386Pages mid=some ls) (parsed0 : view src=.ok old)
    (pages0 : old.i386Pages src=some os) (fixed0 : old.activeRuntimeRows src q.pos q.len (some os)=.ok rows)
    (fixed : v.activeRuntimeRows mid q.pos q.len (some ls)=.ok rows) (names0 : mappedNames src os rows=.ok before)
    (names : mappedNames mid ls rows=.ok before)
    (all : ∀ r ∈ rows, r.1=1 → (before.lookup r.2).isSome=true)
    (whereAt : v.runtimeOrigin (some ls) mid q.pos ((rows.size+1)*v.format.dynamic.size)=.ok span)
    (assign : DynamicRows.assignments mid v.format ⟨span,rows⟩ (keepCursor name before)=.ok words)
    (sectionAt : v.section mid ".dynamic"=.ok dyn)
    (right : Licensed mid words (dyn.file::v.compactionReads dyn))
    (good : dependencyReadings (emit mid words) q=.ok (reads.map (edit name).apply)) :
    ∃ meaning,editCursor src mid (edit name)=.ok ⟨emit mid words,meaning⟩ := by
  have rightRead := DynamicRows.write_useful right
  unfold editCursor
  split
  next h => simp [elect] at h
  rename_i other h
  obtain rfl : other=q := Option.some.inj (h.symm.trans elect)
  simp only [witness read,witness seen,pure_bind,demand,stale,dif_neg,bind,Except.bind,parsed,pages,
    parsed0,pages0,fixed0,fixed,names0,names,beq_self_eq_true,need,ite_true,pure,Except.pure,whereAt]
  rw [constantLoop]
  · simp only [show emit mid []=mid from rfl]
    have a := assign
    unfold keepCursor at a
    simp only [a,sectionAt,rightRead,witness good,pure_bind,demand,dif_pos,bind,Except.bind,pure,Except.pure]
    simp only [dite_false,dite_true,True.intro,a,sectionAt,rightRead,witness good]
    have decideRows (k : Row → Except String Bool) (laws : ∀ r,k r=keepCursor name before r) :
        DynamicRows.assignments mid v.format ⟨span,rows⟩ k=.ok words := by rw [funext laws]; exact assign
    rw [decideRows]
    · simp only [rightRead,witness good,dite_true,dite_false,True.intro]
      exact ⟨by intro z hz; obtain rfl : z=other := Option.some.inj (hz.symm.trans elect); exact ⟨reads,read,good⟩,trivial⟩
    · intro ⟨k,n⟩
      by_cases tag : k=1 <;> cases lookup : before.lookup n <;> simp [keepCursor,tag,lookup]
  · intro x hx prior
    obtain ⟨⟨k,n⟩,i⟩ := x
    by_cases h : k=1
    · subst k
      obtain ⟨b,hb⟩ := Option.isSome_iff_exists.mp (all (1,n) (Array.fst_mem_of_mem_zipIdx hx) rfl)
      by_cases d : b=name <;>
        simp [hb,edit,DependencyEdit.request,rename,d,need,pure,Except.pure,bind,Except.bind]
    · simp [h,pure,Except.pure,bind,Except.bind]
end CompiledDependencies
