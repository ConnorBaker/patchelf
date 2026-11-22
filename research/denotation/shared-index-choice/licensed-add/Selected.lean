import Patchelf.CLI.Flags
open Patchelf.Elf ClassView StoredNeeded
namespace StoredReadIndex

/-- Incumbent first, then the least representable index satisfying every name and the
    caller's original-byte permission. No emitted image occurs in the hypotheses. -/
theorem chosen (sites : Array PathIndex) (text : ByteArray) (site : PathIndex) (goals : Array ByteArray)
    (permit : Nat → Bool) (i : Nat)
    (ok : PathIndex.fits sites text site.field i goals && permit i)
    (priority : i = site.old ∨
      ((PathIndex.fits sites text site.field site.old goals && permit site.old) = false ∧
        i < min site.pool.bytes.size (256 ^ site.field.len) ∧
        ∀ j < i, (PathIndex.fits sites text site.field j goals && permit j) = false)) :
    PathIndex.choose sites text site goals permit = some i := by
  rcases priority with rfl | ⟨old,bound,first⟩
  · simp [PathIndex.choose,ok]
  · simp only [PathIndex.choose,old,Bool.false_eq_true,if_false,List.find?_range_eq_some]
    exact ⟨ok,List.mem_range.mpr bound,fun j hj => by rw [first j hj]; rfl⟩

/-- Complete successful assignment for coalesced sites, using only their finite
    original election and the original value constraints of the normal emitter. -/
theorem planned (sites : Array PathIndex) (text : ByteArray) (goals : Array ByteArray)
    (permit : Span → Nat → Bool) (f : Format) (src : ByteArray) (i : Nat)
    (fixed : Words) (frame : List Span)
    (elect : ∀ site ∈ sites.toList, PathIndex.choose sites text site goals (permit site.field) = some i)
    (license : Licensed src (PathIndex.words f (sites.toList.map (·,i)) ++ fixed) frame) :
    planPathIndices f src text sites (fun _ => true) fixed frame goals permit =
      .ok (some (sites.toList.map (·,i), PathIndex.words f (sites.toList.map (·,i)) ++ fixed)) := by
  suffices ∀ rs : List PathIndex, (∀ r ∈ rs, r ∈ sites.toList) →
      PathIndex.prepareWith sites text (fun _ => true) goals permit rs = .ok (some (rs.map (·,i))) by
    simp [planPathIndices,this _ (fun _ h => h),license,need,bind,Except.bind,pure,Except.pure]
  intro rs
  induction rs with
  | nil => intro; rfl
  | cons r rest ih =>
    intro sub
    have picked := elect r (sub r (by simp))
    have more := ih fun x hx => sub x (by simp [hx])
    by_cases old : r.old = i <;>
      simp [PathIndex.prepareWith,picked,old,more,need,bind,Except.bind,pure,Except.pure]
end StoredReadIndex
#print axioms StoredReadIndex.planned
