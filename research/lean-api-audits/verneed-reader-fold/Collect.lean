import RoleProof
namespace Patchelf.Elf.ClassView.PathVersionNeeds
open StoredNeeded
private def sectionDemand (src : ByteArray) (v : View) (pair : Section × Nat) : Except String (Option (List Demand)) := do
  let (sec,i) := pair
  let f := v.format
  if sec.kind != 0x6ffffffe then return none
  let some pool := v.sections[sec.link]? | throw "missing section VERNEED pool"
  need (sec.file.within src.size && pool.kind == 3 && pool.file.within src.size)
    "invalid section VERNEED extent or pool"
  let count := f.field src f.sectionTable (v.shBase i) .info
  need (count ≤ sec.file.len/16) "section VERNEED count exceeds extent"
  let (words,_) ← (StoredNeeded.versions f sec.file sec.file.pos count).run src
  let strings : StringTable := ⟨pool.file.bytes src⟩
  let demands ← words.mapM fun word => do
    let some provider := strings.lookup (f.read src word.pos word.len)
      | throw "invalid section VERNEED provider"
    let (req,_) ← (StoredNeeded.requirement f sec.file ⟨true,word,strings,strings⟩).run src
    pure (demand provider req)
  return some demands

def sectionsFast (src : ByteArray) (v : View) : Except String (List (List Demand)) :=
  Array.toList <$> v.sections.zipIdx.filterMapM (sectionDemand src v)

private theorem collect (xs : List α) (g : α → Except String (Option β)) (acc : List β) :
    (forIn xs acc fun x b => do
      let y ← g x
      return .yield (match y with | none => b | some z => b ++ [z])) =
    ((acc ++ ·) <$> xs.filterMapM g) := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    cases hg : g x with
    | error m => simp [hg]; rfl
    | ok op =>
      cases op with
      | none =>
        simp only [List.forIn_cons, List.filterMapM_cons, hg]
        exact ih acc
      | some y =>
        simp only [List.forIn_cons, List.filterMapM_cons, hg]
        refine (ih (acc ++ [y])).trans ?_
        cases xs.filterMapM g <;> simp [List.append_assoc] <;> rfl
theorem sections_eq (src : ByteArray) (v : View) : sections src v = sectionsFast src v := by
  unfold sectionsFast
  rw [Array.toList_filterMapM]
  have h := collect v.sections.zipIdx.toList (sectionDemand src v) []
  simp only [List.nil_append, id_map', Array.forIn_toList] at h
  rw [← h]
  unfold sections
  simp only [bind_pure]
  apply congrArg (forIn v.sections.zipIdx ([] : List (List Demand)))
  funext ⟨sec,i⟩ b
  simp only [sectionDemand]
  split
  · rfl
  · cases he : v.sections[sec.link]? <;> simp only [bind_assoc, pure_bind] <;> rfl
def roleFast (src : ByteArray) (v : View) (r : PathNameRole) : Except String (List Demand) := do
  let entries ← MappedRequirements.atRowsAll v src r.layers r.rows r.pool
  return entries.map fun e => demand e.provider e.requirement


def atSourceFast (src : ByteArray) (s : PathNameSource) : Except String Meaning := do
  let linked ← sectionsFast src s.view
  let worlds ← s.worlds.mapM fun (page,roles) => do
    return (page,← roles.mapM (roleFast src s.view))
  return (linked,worlds)

def checkFast (src : ByteArray) (s : PathNameSource) (out : ByteArray) (target : PathNameSource) :
    Except String Unit := do
  if out == src then return
  need ((← atSourceFast src s) == (← atSourceFast out target)) "retained version requirements changed"
theorem role_eq : roleFast = role := by
  unfold roleFast role
  rw [MappedRequirements.atRows_all_eq]
theorem atSource_eq : atSourceFast = atSource := by
  funext src s
  unfold atSourceFast atSource
  rw [← sections_eq, role_eq]
theorem check_eq : checkFast = check := by
  unfold checkFast check
  rw [atSource_eq]
#print axioms check_eq
end Patchelf.Elf.ClassView.PathVersionNeeds
