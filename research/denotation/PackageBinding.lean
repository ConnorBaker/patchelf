import FiniteNeed
import Init.Data.List.Find

/-! Direct slash-free NEEDED names in one namespace, with valid GNU version tables,
strong requirements and eligible exact symbol definitions. Verneed owners are resolved by
alias lookup in the reached namespace. The world supplies expanded directories,
canonical object IDs, discoverable SONAMEs, and the requesting object's scope at the call.
[Name election](https://github.com/bminor/glibc/blob/glibc-2.39/elf/dl-load.c)
[Startup version requirements](https://github.com/bminor/glibc/blob/glibc-2.39/elf/dl-version.c)
[Symbol lookup](https://github.com/bminor/glibc/blob/glibc-2.39/elf/dl-lookup.c) -/

namespace PackageBinding
open ElfDenotation.FiniteNeed
abbrev Name := ByteArray
structure Import where
  owner : Name
  symbol : Name
  version : Name
  deriving BEq

/-- Absent RUNPATH permits the enclosing loaders' RPATHs even when this list is empty. -/
structure DirectPath where
  dirs : List Name
  inheritRpath : Bool
  deriving BEq

structure Package where
  path : DirectPath
  imports : List Import
  needed : List Name
  strong : List (Name × Name)
  deriving BEq

structure World (obj val : Type) where
  before : List Name -- effective LD_LIBRARY_PATH in this process
  after : List Name -- eligible cache and default probes for this request
  openAt : Name → Name → Option Nat
  object : Nat → obj
  advertises : obj → Name → Bool
  scope : List (Name × obj) → List obj
  definition : obj → Name → Name → Option val
  resident : List (Resident Name) := []
  sonames : Nat → List Name := fun _ => []
  inherited : List Name := [] -- enclosing RPATHs in loader-chain order, including main if applicable

structure Binding (obj val : Type) where
  named : obj
  defining : obj
  value : val
  deriving BEq, Repr

inductive Failure where
  | ownerMismatch | missingDependency | missingVersion | missingSymbol
  deriving BEq, Repr

/-- GNU direct search after a miss in the resident namespace. -/
def DirectPath.order (p : DirectPath) (w : World obj val) :=
  (if p.inheritRpath then p.dirs ++ w.inherited ++ w.before else w.before ++ p.dirs) ++ w.after

private def search (w : World obj val) (path : DirectPath) : Env Name (Name × Name) Empty where
  expand n := .ok n
  prepare _ n := .ok ((path.order w).map (fun d => (d,n)))
  probe dn := ((w.openAt dn.1 dn.2).map Probe.hit).getD .continue
  canonical := id
  sonames := w.sonames

private def checkVersion (w : World obj val) (rs : List (Resident Name)) (r : Name × Name) : Option Failure :=
  match resident r.1 rs with
  | none => some .ownerMismatch
  | some obj => if w.advertises (w.object obj) r.2 then none else some .missingVersion

private def binding (w : World obj val) (rs : List (Resident Name)) (loaded : List (Name × obj)) (i : Import) : Except Failure (Binding obj val) := do
  let some named := resident i.owner rs | throw .ownerMismatch
  let some result := (w.scope loaded).findSome? (fun p => (w.definition p i.symbol i.version).map (Binding.mk (w.object named) p))
    | throw .missingSymbol
  return result

/-- Elect every direct dependency, validate all strong Verneed entries, then bind the watched imports. -/
def interpret (w : World obj val) (p : Package) : Except Failure (List (Binding obj val)) := do
  let front := run (search w p.path) ⟨p.needed,none⟩ w.resident
  unless front.stop matches .done do throw .missingDependency
  let loaded := p.needed.zip (front.selected.map w.object)
  if let some e := p.strong.findSome? (checkVersion w front.residents) then throw e
  p.imports.mapM (binding w front.residents loaded)

def substitute (f : Name → Name) (p : Package) := {p with
  needed := p.needed.map f, strong := p.strong.map (Prod.map f id),
  imports := p.imports.map fun (i : Import) => {i with owner := f i.owner}}
def rename (old fresh : Name) := substitute fun n => if n == old then fresh else n
/-- Parsed map order, with the final command-line value first for duplicate keys. -/
def replaceNeeded (pairs : List (Name × Name)) := substitute fun n => (pairs.lookup n).getD n
def setRunpath (path : List Name) (p : Package) := {p with path := ⟨path,false⟩}
theorem substitute_setRunpath : substitute f (setRunpath ds p) = setRunpath ds (substitute f p) := rfl

/-- The lookup succeeds at this occurrence and every earlier candidate misses. -/
def First (xs : List α) (probe : α → Option β) (a : α) (b : β) :=
  ∃ pre post, xs = pre ++ a :: post ∧ probe a = some b ∧ ∀ x ∈ pre, probe x = none

/-- A disk hit introduces its SONAME into the namespace used by later names. -/
inductive Files (w : World obj val) (path : DirectPath) (ids : Name → Nat) (final : List (Resident Name)) :
    List (Resident Name) → List Name → Prop where
  | nil : Files w path ids final final []
  | reused (hit : resident n rs = some (ids n)) (tail : Files w path ids final rs ns) : Files w path ids final rs (n :: ns)
  | opened (miss : resident n rs = none) (chosen : First (path.order w) (w.openAt · n) dir (ids n))
      (tail : Files w path ids final (addAlias w.sonames n (ids n) rs) ns) : Files w path ids final rs (n :: ns)

/-- Independent file, version-table and symbol probes for an installation. -/
structure Available (w : World obj val) (p : Package) (ids : Name → Nat) (final : List (Resident Name)) (calls : Import → Binding obj val) : Prop where
  files : Files w p.path ids final w.resident p.needed
  versions : ∀ r ∈ p.strong, resident r.1 final = some (ids r.1) ∧ w.advertises (w.object (ids r.1)) r.2
  symbols : ∀ i ∈ p.imports, resident i.owner final = some (ids i.owner) ∧ (calls i).named = w.object (ids i.owner) ∧
    First (w.scope (p.needed.map fun n => (n,w.object (ids n)))) (w.definition · i.symbol i.version)
      (calls i).defining (calls i).value

private theorem traverse (xs : List α) (f : α → Except ε β) (g : α → β) (h : ∀ x ∈ xs, f x = .ok (g x)) :
    xs.mapM f = .ok (xs.map g) := by
  induction xs <;> simp_all [bind,Except.bind,pure,Except.pure]

private theorem walked {w : World obj val} (h : First dirs (w.openAt · n) dir found) :
    walk (search w path).probe (dirs.map (fun d => (d,n))) = .chosen found := by
  obtain ⟨pre,post,rfl,hit,miss⟩ := h
  induction pre with
  | nil => simp [walk,search,hit]
  | cons hd tl ih =>
    simpa [walk,search,miss hd (by simp)] using ih (fun d mem => miss d (by simp [mem]))

private theorem elected {w : World obj val} (h : Files w path ids final rs names) (localView : Local Name) (i : Nat) :
    runFrom (search w path) localView i rs names = ⟨names.map ids,.done,final⟩ := by
  induction h generalizing i with
  | nil => rfl
  | @reused n rs ns hit _ ih =>
    have tail := ih (i+1)
    have head : step (search w path) localView rs n = (.chosen (ids n),rs) := by simp [step,search,hit]
    simp only [runFrom,head,tail,List.map_cons]
  | @opened n rs dir ns miss chosen _ ih =>
    have tail := ih (i+1)
    have picked := walked (path := path) chosen
    have head : step (search w path) localView rs n = (.chosen (ids n),addAlias w.sonames n (ids n) rs) := by
      unfold step
      change (match resident n rs with
        | some x => (Outcome.chosen x, rs)
        | none => finish (search w path) n rs _) = _
      rw [miss]
      rw [picked]
      rfl
    simp only [runFrom,head,tail,List.map_cons]

theorem interprets {w : World obj val} (h : Available w p ids final calls) : interpret w p = .ok (p.imports.map calls) := by
  have done := elected h.files ⟨p.needed,none⟩ 0
  let loaded := p.needed.map fun n => (n,w.object (ids n))
  have roster : p.needed.zip ((p.needed.map ids).map w.object) = loaded := by
    dsimp only [loaded]
    generalize p.needed = ns
    induction ns <;> simp_all
  have versions : p.strong.findSome? (checkVersion w final) = none := by
    apply List.findSome?_eq_none_iff.mpr
    intro r mem
    obtain ⟨owner,declared⟩ := h.versions r mem
    simp [checkVersion,owner,declared]
  simp only [interpret,run,done,roster,bind,Except.bind,versions]
  apply traverse
  intro i enrolled
  obtain ⟨owner,named,pre,post,scope,hit,miss⟩ := h.symbols i enrolled
  have chosen : (w.scope loaded).findSome? (fun d => (w.definition d i.symbol i.version).map (Binding.mk (w.object (ids i.owner)) d)) =
      some (calls i) := by
    exact List.findSome?_eq_some_iff.mpr ⟨pre,(calls i).defining,post,scope,by simp [hit,← named],fun d hd => by simp [miss d hd]⟩
  simp only [binding,owner,chosen,pure,Except.pure]

/-- Compare the same caller observations before and after moving a package. Named
and defining objects may use different installation identities in the two worlds. -/
theorem relocated {source : World a b} {dest : World c d} {p : Package}
    (hs : Available source p ids rs calls)
    (hd : Available dest (setRunpath path (substitute f p)) ids' rs' calls')
    (before : Binding a b → obs) (after : Binding c d → obs)
    (keep : ∀ i ∈ p.imports, before (calls i) = after (calls' {i with owner := f i.owner})) :
    (interpret source p).map (List.map before) =
      (interpret dest (setRunpath path (substitute f p))).map (List.map after) := by
  rw [interprets hs,interprets hd]
  simp only [Except.map,substitute,setRunpath,List.map_map,Except.ok.injEq]
  exact List.map_congr_left keep

/-- A preempting definition remains observable at its own call ordinal. -/
theorem interposed {w : World a b} {p : Package} {k : Nat} (h : Available w p ids rs calls)
    (atCall : p.imports[k]? = some i) (different : (calls i).defining ≠ (calls i).named) :
    ∀ v : b, (interpret w p).map (fun (bs : List (Binding a b)) => bs[k]?) ≠ .ok (some (Binding.mk (calls i).named (calls i).named v)) := by
  intro v eq
  rw [interprets h] at eq
  simp only [Except.map,List.getElem?_map,atCall,Option.map_some,Except.ok.injEq,Option.some.injEq] at eq
  exact different (congrArg Binding.defining eq)

def renameSymbols (σ : Name → Name) (p : Package) : Package := {p with
  imports := p.imports.map fun i => {i with symbol := σ i.symbol}}

/-- Only the originally consulted definitions, through the first eligible hit inclusive. -/
def Consulted (xs : List obj) (query : obj → Option val) :=
  xs.take (xs.findIdx (fun o => (query o).isSome) + 1)

private theorem lookup_congr (xs : List obj) (f g : obj → Option val) (tag : obj → val → result)
    (agree : ∀ o ∈ Consulted xs f, f o = g o) :
    xs.findSome? (fun o => (f o).map (tag o)) = xs.findSome? (fun o => (g o).map (tag o)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases e : f x with
    | none =>
      simp [Consulted,List.findIdx_cons,e] at agree
      simpa [e,← agree.1] using ih agree.2
    | some v =>
      have first := agree x (by simp [Consulted,List.findIdx_cons,e])
      simp [e,← first]

/-- Check the renamed providers' declarations for each reached caller query. -/
def SymbolCorrespondence (w : World obj val) (p : Package) (σ : Name → Name)
    (defs : obj → Name → Name → Option val) : Prop :=
  let r := run (search w p.path) ⟨p.needed,none⟩ w.resident
  let scope := w.scope (p.needed.zip (r.selected.map w.object))
  r.stop = .done → p.strong.findSome? (checkVersion w r.residents) = none →
    ∀ i ∈ p.imports, (resident i.owner r.residents).isSome →
    ∀ o ∈ Consulted scope (w.definition · i.symbol i.version), w.definition o i.symbol i.version = defs o (σ i.symbol) i.version

theorem interpret_renameSymbols (w : World obj val) (p : Package) (σ : Name → Name)
    (defs : obj → Name → Name → Option val) (h : SymbolCorrespondence w p σ defs) :
    interpret w p = interpret {w with definition := defs} (renameSymbols σ p) := by
  unfold SymbolCorrespondence at h
  simp only [interpret,renameSymbols,show search {w with definition := defs} p.path = search w p.path from rfl,
    show checkVersion {w with definition := defs} = checkVersion w from rfl]
  generalize run (search w p.path) ⟨p.needed,none⟩ w.resident = front at h ⊢
  let loaded := p.needed.zip (front.selected.map w.object)
  let renameI (i : Import) := {i with symbol := σ i.symbol}
  cases dep : front.stop <;> simp only [reduceCtorEq, ↓reduceIte, bind, Except.bind] <;> try rfl
  cases ver : p.strong.findSome? (checkVersion w front.residents) <;> simp only [List.mapM_map] <;> try rfl
  have same (i : Import) (mem : i ∈ p.imports) : binding w front.residents loaded i =
      binding {w with definition := defs} front.residents loaded (renameI i) := by
    cases owner : resident i.owner front.residents with
    | none => simp [binding,renameI,owner]
    | some n =>
      have past := lookup_congr (w.scope loaded) (w.definition · i.symbol i.version) (defs · (σ i.symbol) i.version)
        (fun o => Binding.mk (w.object n) o) (h dep ver i mem (show (resident i.owner front.residents).isSome by simp [owner]))
      simp only [binding,renameI,owner,past]
  simpa using (List.mapM_subtype (l := p.imports.attach) (f := fun i => binding w front.residents loaded i.val)
    (g := binding {w with definition := defs} front.residents loaded ∘ renameI) same)

end PackageBinding
