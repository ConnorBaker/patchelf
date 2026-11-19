import RoleCore
import FiniteNeed
import PairedNeed
import PairedRegistration
namespace ElfDenotation.NeededMeaning
open Growth LocalRoles LocalRoles.RoleCore
abbrev Meaning := FiniteNeed.Local Text
abbrev Decl := Nat × Option Text

def replaceText (old new text : Text) : Text := if text = old then new else text
def replaceNeeded (old new : Text) (meaning : Meaning) : Meaning :=
  {meaning with needed := meaning.needed.map (replaceText old new)}
def declarations (key : Key) : List Decl := key.entries.map (fun (e : Entry) => (e.row.1.val,e.text))
def rebindDecl (old new : Text) (decl : Decl) : Decl :=
  (decl.1,if decl.1 == 1 then decl.2.map (replaceText old new) else decl.2)
def neededDecls (decls : List Decl) : List Text :=
  (decls.filter (fun d => d.1 == 1)).filterMap Prod.snd
def pathDecls (decls : List Decl) : List Decl := decls.filter (fun d => d.1 == 29)
def projectDecls (decls : List Decl) : Except String Meaning := do
  let path ← match pathDecls decls with
    | [] => pure none
    | [(_,text)] => match text with
      | some text => pure (some text)
      | none => throw "RUNPATH has no observed CString"
    | _ => throw "ambiguous RUNPATH in local search projection"
  return ⟨neededDecls decls,path⟩
def neededTexts (key : Key) : List Text := neededDecls (declarations key)
def projectKey (key : Key) : Except String Meaning := projectDecls (declarations key)
def interpret (source : Buffer) : Except String Meaning := do projectKey (← observeKey source)
def dependencies (env : FiniteNeed.Env Text C Fault) (residents : List (FiniteNeed.Resident Text))
    (source : Buffer) : Except String (FiniteNeed.Frontier Text Fault) :=
  (interpret source).map (fun meaning => FiniteNeed.run env meaning residents)

@[simp] theorem replaceText_self (old text : Text) : replaceText old old text = text := by
  by_cases same : text = old <;> simp [replaceText,same]

@[simp] theorem rebindDecl_self (old : Text) (decl : Decl) : rebindDecl old old decl = decl := by
  rcases decl with ⟨tag,text⟩
  cases text <;> simp [rebindDecl]

theorem rebindDecl_nohit (old new : Text) (decl : Decl)
    (nohit : decl.1 ≠ 1 ∨ decl.2 ≠ some old) : rebindDecl old new decl = decl := by
  rcases decl with ⟨tag,text⟩
  rcases nohit with notTag | notText
  · simp [rebindDecl,notTag]
  · cases text with
    | none => simp [rebindDecl]
    | some text =>
      have different : text ≠ old := fun eq => notText (by simp [eq])
      simp [rebindDecl,replaceText,different]

theorem map_rebindDecl_nohit (old new : Text) (decls : List Decl)
    (nohit : ∀ decl ∈ decls, decl.1 ≠ 1 ∨ decl.2 ≠ some old) :
    decls.map (rebindDecl old new) = decls := by
  induction decls with
  | nil => rfl
  | cons decl decls ih =>
    rw [List.map_cons,rebindDecl_nohit old new decl (nohit decl (by simp))]
    exact congrArg (List.cons decl) (ih (fun d member => nohit d (by simp [member])))

@[simp] theorem map_rebindDecl_self (old : Text) (decls : List Decl) :
    decls.map (rebindDecl old old) = decls := by
  induction decls with
  | nil => rfl
  | cons decl decls ih => simp only [List.map_cons,rebindDecl_self,ih]

theorem neededTexts_eq_legacyForm (key : Key) :
    neededTexts key = (key.entries.filter (fun (entry : Entry) => entry.row.1.val == 1)).filterMap Entry.text := by
  simp [neededTexts,neededDecls,declarations,List.filter_map,List.filterMap_map,Function.comp_def]

theorem pathDecls_declarations (key : Key) :
    pathDecls (declarations key) =
      (key.entries.filter (fun (entry : Entry) => entry.row.1.val == 29)).map (fun (e : Entry) => (e.row.1.val,e.text)) := by
  simp [pathDecls,declarations,List.filter_map,Function.comp_def]

theorem projectKey_eq_legacyForm (key : Key) :
    projectKey key = (do
      let path ← match key.entries.filter (fun (entry : Entry) => entry.row.1.val == 29) with
        | [] => pure none
        | [entry] => match entry.text with
          | some text => pure (some text)
          | none => throw "RUNPATH has no observed CString"
        | _ => throw "ambiguous RUNPATH in local search projection"
      return (⟨(key.entries.filter (fun (entry : Entry) => entry.row.1.val == 1)).filterMap Entry.text,path⟩ : Meaning)) := by
  simp only [projectKey,projectDecls,pathDecls_declarations]
  change (do
    let path ← match (key.entries.filter (fun (entry : Entry) => entry.row.1.val == 29)).map (fun (e : Entry) => (e.row.1.val,e.text)) with
      | [] => pure none
      | [(_,text)] => match text with
        | some text => pure (some text)
        | none => throw "RUNPATH has no observed CString"
      | _ => throw "ambiguous RUNPATH in local search projection"
    return (⟨neededTexts key,path⟩ : Meaning)) = _
  rw [neededTexts_eq_legacyForm]
  cases entries : key.entries.filter (fun (entry : Entry) => entry.row.1.val == 29) with
  | nil => rfl
  | cons entry rest => cases rest <;> rfl

theorem neededDecls_rebind (old new : Text) (decls : List Decl) :
    neededDecls (decls.map (rebindDecl old new)) = (neededDecls decls).map (replaceText old new) := by
  induction decls with
  | nil => rfl
  | cons decl decls ih =>
    simp only [neededDecls] at ih
    rcases decl with ⟨tag,text⟩
    by_cases one : tag = 1
    · subst tag; cases text <;> simp [neededDecls,rebindDecl,ih]
    · simp [neededDecls,rebindDecl,one,ih]

theorem pathDecls_rebind (old new : Text) (decls : List Decl) :
    pathDecls (decls.map (rebindDecl old new)) = pathDecls decls := by
  induction decls with
  | nil => rfl
  | cons decl decls ih =>
    simp only [pathDecls] at ih
    rcases decl with ⟨tag,text⟩
    by_cases path : tag = 29
    · subst tag; simp [pathDecls,rebindDecl,ih]
    · simp [pathDecls,rebindDecl,path,ih]

theorem projectDecls_commutes (old new : Text) (decls : List Decl) :
    projectDecls (decls.map (rebindDecl old new)) =
      (projectDecls decls).map (replaceNeeded old new) := by
  simp only [projectDecls,pathDecls_rebind,neededDecls_rebind]
  cases paths : pathDecls decls with
  | nil => rfl
  | cons entry rest =>
    cases rest with
    | nil => cases entry with | mk tag text => cases text <;> rfl
    | cons => rfl

theorem projectKey_commutes (old new : Text) (before after : Key)
    (effect : declarations after = (declarations before).map (rebindDecl old new)) :
    projectKey after = (projectKey before).map (replaceNeeded old new) := by
  rw [projectKey,effect]
  exact projectDecls_commutes old new _

theorem interpret_commutes (old new : Text) (source target : Buffer) (before after : Key)
    (sourceObserved : observeKey source = .ok before)
    (targetObserved : observeKey target = .ok after)
    (effect : declarations after = (declarations before).map (rebindDecl old new)) :
    interpret target = (interpret source).map (replaceNeeded old new) := by
  simpa [interpret,sourceObserved,targetObserved,Bind.bind,Except.bind] using projectKey_commutes old new before after effect

theorem provider_frontier (old new : Text) (source target : Buffer)
    (original : Meaning) (sourceMeaning : interpret source = .ok original)
    (meaningEffect : interpret target = (interpret source).map (replaceNeeded old new))
    (a : FiniteNeed.Env Text C Fault) (b : FiniteNeed.Env Text D Fault)
    (ra rb : List (FiniteNeed.Resident Text)) (R : Text → Text → Prop) (ρ : Nat → Nat)
    (conditions : FiniteNeed.Paired.Reachable R ρ a b original (replaceNeeded old new original)
      original.needed (replaceNeeded old new original).needed ra rb) :
    ∃ first last, dependencies a ra source = .ok first ∧ dependencies b rb target = .ok last ∧
      FiniteNeed.Paired.Frontiers R ρ first last := by
  refine ⟨FiniteNeed.run a original ra,FiniteNeed.run b (replaceNeeded old new original) rb,?_,?_,?_⟩
  · simp [dependencies,sourceMeaning,Except.map]
  · simp [dependencies,meaningEffect,sourceMeaning,Except.map]
  · exact FiniteNeed.Paired.run_transport conditions

#print axioms projectKey_eq_legacyForm
#print axioms projectDecls_commutes
#print axioms interpret_commutes
#print axioms provider_frontier
end ElfDenotation.NeededMeaning
