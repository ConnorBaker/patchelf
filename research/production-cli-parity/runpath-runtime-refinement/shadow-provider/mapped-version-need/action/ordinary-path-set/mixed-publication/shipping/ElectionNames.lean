import Patchelf.Elf.PathRoleRequest
import FactorAction
open Patchelf.Elf ClassView StoredNeeded MappedRequirements
namespace Mixed
private theorem bound {a : Except String α} {k : α → Except String β}
    (h : a >>= k = .ok z) : ∃ x, a = .ok x ∧ k x = .ok z := by
  cases a <;> simp_all [bind,Except.bind]
private theorem role_read (h : readRole v b ls o = .ok r) :
    v.mappedRefs b ls o = .ok r.strings := by
  unfold readRole at h
  obtain ⟨⟨base,rows⟩,hd,h⟩ := bound h
  obtain ⟨⟨addr,pool⟩,hp,h⟩ := bound h
  obtain ⟨refs,hr,h⟩ := bound h
  obtain ⟨needs,_,h⟩ := bound h
  obtain ⟨sym,_,h⟩ := bound h
  obtain ⟨defs,_,h⟩ := bound h
  cases h
  simp [View.mappedRefs,View.mappedStringTable,hd,hp,hr,bind,Except.bind,pure,Except.pure]
private theorem role_list {os : List Nat} {v : View} (h : os.mapM (readRole v b ls) = .ok rs) :
    os.mapM (fun o => v.mappedRefs b ls o) = .ok (rs.map (·.strings)) := by
  induction os generalizing rs with
  | nil => cases h; rfl
  | cons o os ih =>
    rw [List.mapM_cons] at h ⊢
    obtain ⟨r,first,h⟩ := bound h
    obtain ⟨tail,rest,h⟩ := bound h
    cases h
    simp [role_read first,ih rest,bind,Except.bind,pure,Except.pure]
theorem names_of_elect (h : elect b = .ok (some s)) :
    (do (← view b).stringRoles b) = Except.ok s.names := by
  unfold elect at h
  obtain ⟨v,hv,h⟩ := bound h
  cases hl : v.i386Pages b with
  | none => simp [hl,pure,Except.pure] at h
  | some ls =>
    simp only [hl] at h
    obtain ⟨obj,_,h⟩ := bound h
    obtain ⟨linked,hlink,h⟩ := bound h
    obtain ⟨origins,ho,h⟩ := bound h
    obtain ⟨rs,hm,h⟩ := bound h
    obtain ⟨data,_,h⟩ := bound h
    cases h
    simp [hv,View.stringRoles,hlink,hl,ho,role_list hm,Source.names,bind,Except.bind,pure,Except.pure]
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq

def renamedRows (ps : List Names) (rs : List StringRefs) :=
  rs.map (Array.map fun (tag,name) => (tag,if tag == 1 then rename ps name else name))

private theorem names_checked {s t : Source} (h : (s.meaning ps == t.meaning []) = true) :
    renamedRows ps s.names = t.names := by
  change ((_ && ((_ == _) && _)) = true) at h
  simp only [Bool.and_eq_true] at h
  have hr := h.2.1
  have hnames : renamedRows ps s.names = renamedRows [] t.names := eq_of_beq hr
  simpa [renamedRows,rename,Function.comp_def] using hnames

/-- Test the requested path on the original role names after applying just the
dependency renaming. The replacement winner has already checked these names. -/
def fixedPath (s : Source) (req : Option (Nat × ByteArray)) (ps : List Names) :=
  checkPathRoleRequest s.names (renamedRows ps s.names) req ps

theorem published_roles (before : elect b = .ok (some s))
    (fixed : fixedPath s req ps = .ok ()) (keep : checkElected (some s) dst ps = .ok ()) :
    RoleRequest b dst req ps stringRefTag := by
  unfold checkElected at keep
  obtain ⟨o,eo,keep⟩ := bound keep
  cases o with
  | none => contradiction
  | some t =>
    have eq : (s.meaning ps == t.meaning []) = true := by
      by_cases h : (s.meaning ps == t.meaning []) = true
      · exact h
      · simp [need,h] at keep
    exact ⟨_,_,names_of_elect before,names_of_elect eo,
      (names_checked eq) ▸ (checker_iff _ _ _ _).mp fixed⟩
end Mixed
#print axioms Mixed.published_roles
