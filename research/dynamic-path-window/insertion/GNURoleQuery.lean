import SelectedHash
namespace ElfDenotation.GNURoleQuery
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles SelectedHash
abbrev Roles := Nat → List Nat
abbrev RoleMeaning := RoleCore.Name × List UInt8 × List Nat

def sectionIndex (order : ByteOrder) (m : SelectedSymbols.Meaning) : Nat :=
  match order with
  | .little => (m.2 ⟨2,by decide⟩).toNat+256*(m.2 ⟨3,by decide⟩).toNat
  | .big => 256*(m.2 ⟨2,by decide⟩).toNat+(m.2 ⟨3,by decide⟩).toNat

/-- Only the raw section ordinal is interpreted through an explicit external role map. -/
def meaning (roles : Roles) (order : ByteOrder) (m : SelectedSymbols.Meaning) : RoleMeaning :=
  (m.1,((List.finRange 20).filter (fun i => i.val != 2 && i.val != 3)).map m.2,
    roles (sectionIndex order m))

def context (roles : Roles) (predicate : Nat → RoleMeaning → Bool) : Context :=
  fun order index symbol => predicate index (meaning roles order symbol)

/-- Explicit replay context: section ordinals refer to actual name, kind,
address, flags and size. Zero/reserved indices retain their raw identity. -/
def roles (image : SharedDocument.Image) (index : Nat) : List Nat :=
  if index = 0 ∨ 0xff00 ≤ index then [index] else
  match image.sections.rows[index]?,image.sections.names[index]? with
  | some row,some name =>
    [0,name.val.length] ++ name.val.map UInt8.toNat ++
      [SectionVersions.field row .kind,SectionVersions.field row .address,
       SectionVersions.field row .flags,SectionVersions.field row .fileSize]
  | _,_ => [1,index]

structure View where
  symbols : List RoleMeaning
  first : Nat
  deriving DecidableEq

def nameAt (symbols : List RoleMeaning) (i : Nat) : List UInt8 :=
  match symbols[i]? with
  | some (.named text,_) => text.val
  | _ => []

def query (view : View) (predicate : Nat → RoleMeaning → Bool) (text : List UInt8) : List Nat :=
  (List.range view.symbols.length).filter fun i => view.first ≤ i &&
    nameAt view.symbols i == text && (view.symbols[i]?).any (predicate i)

/-- Observable answers to BOTH existing executable lookup interfaces. -/
def Answers (obs : Observation) (selectedRoles : Roles) (view : View) : Prop :=
  ∀ predicate text,
    checkedGNU obs (context selectedRoles predicate) text = .ok (some (query view predicate text)) ∧
    gnuQuery obs (context selectedRoles predicate) text = some (.ok (query view predicate text))

abbrev Agreement (left right : Observation) (oldRoles newRoles : Roles) : Prop :=
  ∀ predicate text,
    checkedGNU left (context oldRoles predicate) text = checkedGNU right (context newRoles predicate) text ∧
    gnuQuery left (context oldRoles predicate) text = gnuQuery right (context newRoles predicate) text

theorem Answers.trans (old : Answers left oldRoles a) (new : Answers right newRoles b)
    (same : a = b) : Agreement left right oldRoles newRoles := by
  cases same
  intro predicate text
  exact ⟨(old predicate text).1.trans (new predicate text).1.symm,
    (old predicate text).2.trans (new predicate text).2.symm⟩

/-- One validated table denotes its actual queries, independently of another file. -/
theorem actual_query (selectedRoles : Roles) (present : obs.gnu = some payload)
    (valid : SymbolHash.SourceGNUValid (gnuTable obs.symbols.length payload) (names obs.symbols))
    : Answers obs selectedRoles ⟨obs.symbols.map (meaning selectedRoles obs.order),payload.header.first.toNat⟩ := by
  intro predicate text
  have result : ((List.range obs.symbols.length).filter fun i => payload.header.first.toNat ≤ i &&
      names obs.symbols i == text && eligible obs (context selectedRoles predicate) i) =
      query ⟨obs.symbols.map (meaning selectedRoles obs.order),payload.header.first.toNat⟩ predicate text := by
    simp only [query,List.length_map]
    apply List.filter_congr
    intro i hi
    have nameEq : nameAt (obs.symbols.map (meaning selectedRoles obs.order)) i = names obs.symbols i := by
      simp only [nameAt,names,List.getElem?_map]
      cases h : obs.symbols[i]? with
      | none => rfl
      | some s => rcases s with ⟨name,rest⟩; cases name <;> rfl
    rw [nameEq]
    simp only [eligible,List.getElem?_map,Option.any_map]
    rfl
  constructor
  · rw [checkedGNU_complete obs _ _ present valid,result]
  · simp only [gnuQuery,present,Option.map_some]
    rw [valid.lookup_complete]
    exact congrArg (fun xs => some (Except.ok xs : Except String (List Nat))) result

def observe (obs : Observation) (selectedRoles : Roles) : Except String
    {view : View // Answers obs selectedRoles view} :=
  match present : obs.gnu with
  | none => .error "selected GNU table required"
  | some payload =>
    if valid : SymbolHash.SourceGNUValid (gnuTable obs.symbols.length payload) (names obs.symbols) then
      .ok ⟨⟨obs.symbols.map (meaning selectedRoles obs.order),payload.header.first.toNat⟩,
        actual_query selectedRoles present valid⟩
    else .error "selected GNU table invalid"
/-- Actual diagnostic adapter; no duplicate pairwise validity or query proof. -/
def comparison (left right : Observation) (oldRoles newRoles : Roles) :
    Except String (PLift (Agreement left right oldRoles newRoles)) := do
  let old ← observe left oldRoles
  let new ← observe right newRoles
  if same : old.val = new.val then
    return ⟨Answers.trans old.property new.property same⟩
  else throw "GNU query meanings differ"
end ElfDenotation.GNURoleQuery
