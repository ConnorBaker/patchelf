import NixFixup
open Editor Header Dynamic CommandLaw
namespace NixFixup
/-- An unchanged path leaves even an unwritable source alone. A changed path carries
    concrete writes certified by the shared fitting interpretation. -/
inductive Assignment (src old target : ByteArray) (names : Dynamic.Names) where
  | keep (same : old = target) (original : FitPath.FreshNames src names old)
  | change (writes : Writes) (different : old ≠ target) (uncached : cacheMarker src = false)
      (named : FitPath.FreshNames (emit src writes) (FitPath.namesAfter names target) target)
      (altered : emit src writes ≠ src) (store : StoredPaths src (emit src writes) (setSearchPath false target))
      (objects : FitPath.KeptObjects src (emit src writes))
      (edit : Dynamic.edit src (setSearchPath false target) = .ok (emit src writes))

def Assignment.bytes (a : Assignment src old target names) :=  match a with
  | .keep .. => src | .change ws .. => emit src ws

variable {m : Type → Type} {σ : Type} [Monad m] [MonadLiftT m (StateM σ)] [LawfulMonadLiftT m (StateM σ)]
private abbrev wanted (eligible : ByteArray → m Bool) (state : σ) (old : ByteArray) (names : Dynamic.Names) :=
  ((monadLift (SearchPath.shrink eligible old (Wheel.selected names 1) []) : StateM σ ByteArray) state).1

structure PlanM (src : ByteArray) (eligible : ByteArray → m Bool) (state : σ) where
  names : Dynamic.Names
  old : ByteArray
  header : check src = .ok ()
  original : pathNames? src = .ok (some names)
  runpath : Wheel.selected names 29 = [old]
  noLegacy : Wheel.selected names 15 = []
  assignment : Assignment src old (wanted eligible state old names) names

def planM (src : ByteArray) (eligible : ByteArray → m Bool) (state : σ) : Option (PlanM src eligible state) := do
  let ⟨(),head⟩ ← (witness (check src)).toOption
  let ⟨some ns,found⟩ ← (witness (pathNames? src)).toOption | none
  let [old] := Wheel.selected ns 29 | none
  let ⟨single,noLegacy⟩ ← FileReading.verified (Wheel.selected ns 29 = [old] ∧ Wheel.selected ns 15 = [])
  let path := wanted eligible state old ns
  if same : old = path then
    let ⟨linked,named⟩ ← FileReading.verified ((Dynamic.read src).toOption = some ns ∧ (printPath? src).toOption = some (some old))
    return ⟨ns,old,head,found,single,noLegacy,.keep same ⟨FileReading.okOfSome linked,found,FileReading.okOfSome named⟩⟩
  else
    let ⟨cache⟩ ← FileReading.verified (cacheMarker src = false)
    let ⟨(_,ws),named,success,_,store⟩ ← FitPath.assignment src path ns
    have changed : emit src ws ≠ src := by
      intro eq
      have names := Option.some.inj (Except.ok.inj (found.symm.trans (eq ▸ named.2.1)))
      obtain ⟨pre,post,rows,_⟩ := List.lookup_eq_some_iff.mp (Wheel.selected_runpath single)
      have roles := List.map_eq_map_iff.mp ((List.map_id ns).trans names) (29,old) (by simp [rows])
      exact same (Prod.mk.inj roles).2
    return ⟨ns,old,head,found,single,noLegacy,.change ws same cache named changed store success.2.2 success.1⟩

/-- Every unchanged input preserves every file reading by identity. A changed assignment
    publishes the mapped roles and the exact original/final stored comparison windows. -/
def Assignment.Facts (a : Assignment src old target names) : Prop :=
    (a.bytes = src ∧ FitPath.FreshNames src names target) ∨
    (FitPath.FreshNames a.bytes (FitPath.namesAfter names target) target ∧
      Realizes src a.bytes (setSearchPath false target) ∧ StoredPaths src a.bytes (setSearchPath false target) ∧ FitPath.KeptObjects src a.bytes)

theorem Assignment.observations (a : Assignment src old target names) : a.Facts := by
  cases a with
  | keep same seen => exact .inl ⟨rfl,same ▸ seen⟩
  | change ws _ _ seen _ store objects edit => exact .inr ⟨seen,(edit_reads edit).1,store,objects⟩

def PlanM.Published {eligible : ByteArray → m Bool} {state : σ} (p : PlanM src eligible state) : Prop := ∀ (file : String) w env wr next,
  file.startsWith "-" = false → (IO.getEnv "PATCHELF_DEBUG" : IO _) w = .ok none env →
  Editor.SearchPath.readFile file env = .ok src wr →
  Recorded.Opened src (Recorded.answerM eligible state p.old (Wheel.selected p.names 1) []).2.2 wr next →
  mainBytes (["--shrink-rpath",file].map String.toUTF8) w = fileResultAt file src p.assignment.bytes next

theorem PlanM.file {eligible : ByteArray → m Bool} {state : σ} (p : PlanM src eligible state) : p.Published := by
  intro file w env wr next plain quiet read opens
  apply publishWith file plain p.header p.original p.runpath p.noLegacy _ quiet read
    (Recorded.selectedM src p.old eligible state (Wheel.selected p.names 1) [] opens)
  cases p.assignment with
  | keep same _ => exact .inl ⟨same,rfl⟩
  | change ws diff cache _ changed _ _ edit => exact .inr ⟨diff,cache,edit,changed⟩
/-- Return the original elected rows and the forecast file, with both consumer and file effects. -/
def construct (src : ByteArray) (eligible : ByteArray → m Bool) (state : σ) :
    Option {p : PlanM src eligible state // p.assignment.Facts ∧ p.Published} := do
  let p ← planM src eligible state
  return ⟨p,p.assignment.observations,p.file⟩
end NixFixup
