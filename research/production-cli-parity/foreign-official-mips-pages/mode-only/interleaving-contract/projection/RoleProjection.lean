import Patchelf.Elf.MappedPathSet
open Patchelf Elf ClassView
namespace PathProjection
private local instance : ReflBEq ByteArray where
  rfl := by intro x; cases x with | mk a => exact beq_self_eq_true a
abbrev Refs := Array (Nat × ByteArray)
def kept (xs : Refs) := xs.filter fun r => !pathTag r.1
def paths (xs : Refs) := xs.filter fun r => pathTag r.1
def decoded (raw : ByteArray) := (StringTable.findNullFrom raw 0 0).getD raw

theorem project (xs : Refs) (mode : pathTag tag=true) (one : paths xs=#[(old,name)]) (choice : Option ByteArray) :
    kept (setPathRefs tag choice xs)=kept xs ∧
    paths (setPathRefs tag choice xs)=#[(tag,choice.getD name)] := by
  let put := fun (r : Nat × ByteArray) => if pathTag r.1 then (tag,choice.getD r.2) else r
  have select (r : Nat × ByteArray) : pathTag (put r).1=pathTag r.1 := by
    rcases r with ⟨k,b⟩; by_cases h : pathTag k=true <;> simp [put,h,mode]
  have oldTag := Array.mem_filter.mp (one ▸ (show (old,name) ∈ #[(old,name)] by simp) : (old,name) ∈ paths xs)
  constructor
  · change (xs.map put).filter _ = _
    rw [Array.filter_map]
    have p : (fun r => !pathTag r.1) ∘ put = fun r => !pathTag r.1 := by funext x; simp [Function.comp,select]
    rw [p]
    apply (Array.map_congr_left (g:=id) ?_).trans (Array.map_id _)
    intro x h
    have hn := (Array.mem_filter.mp h).2
    simp_all [put]
  · change (xs.map put).filter _ = _
    rw [Array.filter_map]
    have p : (fun r => pathTag r.1) ∘ put = fun r => pathTag r.1 := by funext x; exact select x
    rw [p,show (xs.filter fun r => pathTag r.1)=_ from one]
    simp [put,oldTag.2]

theorem weak {before after : List Refs} {tag : Nat} {raw : ByteArray}
    (count : before.length=after.length)
    (agree : ∀ pair ∈ before.zip after,
      kept pair.2=kept pair.1 ∧ paths pair.2=#[(tag,decoded raw)] ∧ (paths pair.1).isEmpty=false) :
    checkPathRoleRequest before after (some (tag,raw)) []=.ok () := by
  unfold checkPathRoleRequest
  have nodup (xs : Refs) : xs.map (fun (k,b) => (k,if k == 1 then (([] : List (ByteArray × ByteArray)).reverse.lookup b).getD b else b))=xs := by simp
  apply (show ∀ b, b=true → need b "published dynamic strings differ from their role requests"=.ok () from fun b h => h ▸ rfl) _ 
  simp only [count,beq_self_eq_true,Bool.true_and]
  apply List.all_eq_true.mpr
  intro p hp
  obtain ⟨k,pa,act⟩ := agree p hp
  rcases p with ⟨x,y⟩
  change (kept y == (kept x).map _ && paths y == (if raw.isEmpty && (paths x).isEmpty then #[] else #[(tag,decoded raw)])) = true
  simp only [nodup,k,pa,act,Bool.and_false, Bool.false_eq_true,↓reduceIte,beq_self_eq_true,Bool.and_self]

def readable (xs : Refs) : PathStrings := xs.map fun (k,s) => (k,some s)
theorem grouped (xs ys : Refs) (nonpath : kept ys=kept xs) (one : paths ys=#[(tag,b)]) :
    ((readable ys).filter (fun r => !pathTag r.1) ++ MappedPathSet.paths (readable ys)) =
    (readable xs).filter (fun r => !pathTag r.1) ++ #[(tag,some b)] := by
  simp only [readable,MappedPathSet.paths,Array.filter_map]
  change (readable (kept ys) ++ readable (paths ys)) = readable (kept xs) ++ _
  rw [nonpath,one]; simp [readable]
theorem strict_implies_checker (roles : List Refs) (mode : pathTag tag=true) (choice : Option ByteArray)
    (raw : ByteArray) (one : ∀ xs ∈ roles, ∃ k b, paths xs=#[(k,b)] ∧ choice.getD b=decoded raw) :
    checkPathRoleRequest roles (roles.map (setPathRefs tag choice)) (some (tag,raw)) []=.ok () := by
  apply weak (by simp)
  intro p hp
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hp
  have bound : i<roles.length := by simpa using hi
  simp only [List.getElem_zip,List.getElem_map]
  obtain ⟨k,b,active,chosen⟩ := one roles[i] (List.getElem_mem _)
  obtain ⟨keeps,path⟩ := project roles[i] mode active choice
  exact ⟨keeps,chosen ▸ path,by simp [active]⟩

private def singletonRole (symbols : PathSymbolNames) (xs : Refs) : PathNameMeaning :=
  ⟨symbols,#[readable xs],[]⟩

theorem normalized (symbols : PathSymbolNames) (xs ys : Refs) (force : Bool) (b : ByteArray)
    (active : paths xs=#[(old,name)]) (keeps : kept ys=kept xs)
    (path : paths ys=#[(if force then 15 else 29,b)]) :
    MappedPathSet.normalize (singletonRole symbols ys) =
      MappedPathSet.setMeaning (singletonRole symbols xs) b force := by
  have before : MappedPathSet.paths (readable xs)=#[(old,some name)] := by
    unfold readable MappedPathSet.paths; rw [Array.filter_map]
    change readable (paths xs)=_
    simp [active,readable]
  simpa [MappedPathSet.normalize,MappedPathSet.setMeaning,MappedPathSet.mapStrings,singletonRole,before]
    using grouped xs ys keeps path
end PathProjection
