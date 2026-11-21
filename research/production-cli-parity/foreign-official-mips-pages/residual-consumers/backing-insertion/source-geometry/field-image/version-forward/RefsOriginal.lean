import RoleOriginal
open Patchelf Elf ClassView Fields
namespace Fields.VersionGrowth

private theorem filterBy {f g : α → Except String (Option β)} (xs : List α)
    (h : ∀ x ∈ xs, f x=g x) : xs.filterMapM f=xs.filterMapM g := by
  induction xs with
  | nil => rfl
  | cons a as ih => simp only [List.filterMapM_cons,h a (by simp),ih (fun x hx => h x (by simp [hx]))]

/-- Every selected string reference uses the same code at both pool origins.
    Other bytes in the source pool may be scrubbed or appended. -/
def refsAcross (old new : ByteArray) (rows : Array Row) : Except String
    {names // refStrings old rows=.ok names ∧ refStrings new rows=.ok names} := do
  let ⟨names,seen⟩ ← readOk (refStrings old rows)
  let ⟨keep⟩ ← confirm (∀ r∈rows, stringRefTag r.1=true → (StringTable.mk old).lookup r.2=(StringTable.mk new).lookup r.2)
    "string-reference index no longer names the same bytes"
  have equal : refStrings old rows=refStrings new rows := by
    cases rows with | mk xs =>
      simp only [refStrings,List.filterMapM_toArray]
      apply congrArg
      apply filterBy
      intro r mem
      by_cases ok : stringRefTag r.1=true
      · have eq := keep r (by simpa using mem) ok
        simp only [ok,if_true,readRef,eq]
      · simp [ok]
  return ⟨names,seen,equal ▸ seen⟩

def tailWords (src : ByteArray) (f : Format) (dyn : ClassView.Section) (n : Nat) :=
  ((Array.range (dyn.file.len/f.dynamic.size)).drop (n+1)).map fun i =>
    let row := f.field src f.dynamic (dyn.file.pos+i*f.dynamic.size)
    (row .tag,row .value)

def residualPlan (src : ByteArray) (ov : View) (p : PlacementImage) (m : Move)
    (es : List Fields.Assignment) (dyn : ClassView.Section) (rows : Array Row) : Except String
    {names // (do mipsPathResidual ov src (← ov.section src ".dynamic") (← ov.section src ".dynstr"))=
      .ok (sourceTail p es dyn.file rows.size,names) ∧ refStrings m.payload (sourceTail p es dyn.file rows.size)=.ok names} := do
  let ⟨od,ds⟩ ← readOk (ov.section src ".dynamic")
  let ⟨op,ps⟩ ← readOk (ov.section src ".dynstr")
  let ⟨active,seen⟩ ← readOk (ov.format.rows src od.file)
  let old := tailWords src ov.format od active.size
  let ⟨cells⟩ ← confirm (old=sourceTail p es dyn.file rows.size) "dormant DYNAMIC words changed"
  let ⟨refs,h,k⟩ ← refsAcross (op.file.bytes src) m.payload old
  return ⟨refs,by simp only [ds,ps,mipsPathResidual,seen,bind,Except.bind]; change (do return (old,← refStrings (op.file.bytes src) old))=_; rw [h,cells]; rfl,
    cells ▸ k⟩
end Fields.VersionGrowth
