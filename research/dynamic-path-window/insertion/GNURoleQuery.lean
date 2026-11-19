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

/-- Finite actual-observation certificate. It is independent of query and predicate. -/
def certificate (left right : Observation) (oldRoles newRoles : Roles) : Bool :=
  match left.gnu,right.gnu with
  | some old,some new => decide (
    left.symbols.map (meaning oldRoles left.order) = right.symbols.map (meaning newRoles right.order) ∧
    old.header.first = new.header.first ∧
    SymbolHash.SourceGNUValid (gnuTable left.symbols.length old) (names left.symbols) ∧
    SymbolHash.SourceGNUValid (gnuTable right.symbols.length new) (names right.symbols))
  | _,_ => false

/-- ALL byte-string queries, and ALL predicates on the declared role-aware observation. -/
theorem all_queries (checked : certificate left right oldRoles newRoles = true)
    (predicate : Nat → RoleMeaning → Bool) (query : List UInt8) :
    checkedGNU left (context oldRoles predicate) query =
      checkedGNU right (context newRoles predicate) query := by
  cases oldGNU : left.gnu with
  | none => simp [certificate,oldGNU] at checked
  | some old =>
    cases newGNU : right.gnu with
    | none => simp [certificate,oldGNU,newGNU] at checked
    | some new =>
      simp only [certificate,oldGNU,newGNU] at checked
      have facts := of_decide_eq_true (show decide _ = true from checked)
      obtain ⟨symbols,first,oldValid,newValid⟩ := facts
      have nameLists := congrArg (fun xs : List RoleMeaning => xs.map Prod.fst) symbols
      simp only [List.map_map] at nameLists
      have namesEq : names left.symbols = names right.symbols := by
        funext i
        have selected := congrArg (fun xs => xs[i]?) nameLists
        simp only [List.getElem?_map] at selected
        unfold names
        cases old : left.symbols[i]? with
        | none => cases fresh : right.symbols[i]? <;> simp_all [meaning]
        | some x =>
          cases fresh : right.symbols[i]? with
          | none => simp_all [meaning]
          | some y =>
            have nameEq : x.1 = y.1 := by simpa [old,fresh,meaning] using selected
            rcases x with ⟨xn,xr⟩
            rcases y with ⟨yn,yr⟩
            dsimp at nameEq
            cases nameEq
            cases xn <;> rfl
      have count := congrArg List.length symbols
      simp only [List.length_map] at count
      rw [checkedGNU_complete left _ _ oldGNU oldValid,checkedGNU_complete right _ _ newGNU newValid]
      rw [count,first,namesEq]
      congr 3
      funext i
      have selected := congrArg (fun xs => xs[i]?) symbols
      simp only [List.getElem?_map] at selected
      have eligibleEq : eligible left (context oldRoles predicate) i =
          eligible right (context newRoles predicate) i := by
        change (left.symbols[i]?).any (fun m => predicate i (meaning oldRoles left.order m)) =
          (right.symbols[i]?).any (fun m => predicate i (meaning newRoles right.order m))
        simpa only [Option.any_map,Function.comp_def] using congrArg (fun x => x.any (predicate i)) selected
      rw [eligibleEq]
private theorem query_checked {ctx : Context} {query : List UInt8} (present : obs.gnu = some payload)
    (valid : SymbolHash.SourceGNUValid (gnuTable obs.symbols.length payload) (names obs.symbols)) :
    gnuQuery obs ctx query = match checkedGNU obs ctx query with
      | .ok (some indices) => some (.ok indices)
      | .ok none => none
      | .error error => some (.error error) := by
  simp only [gnuQuery,checkedGNU,present,SymbolHash.checkSourceGNU,valid,↓reduceDIte,
    Bind.bind,Except.bind,Pure.pure,Except.pure,Option.map_some]
  cases (gnuTable obs.symbols.length payload).lookup (names obs.symbols) (eligible obs ctx) query <;> rfl

/-- The same certificate also covers the actual unchecked GNU lookup observer. -/
theorem all_actual_queries (checked : certificate left right oldRoles newRoles = true)
    (predicate : Nat → RoleMeaning → Bool) (query : List UInt8) :
    gnuQuery left (context oldRoles predicate) query =
      gnuQuery right (context newRoles predicate) query := by
  cases oldGNU : left.gnu with
  | none => simp [certificate,oldGNU] at checked
  | some old =>
    cases newGNU : right.gnu with
    | none => simp [certificate,oldGNU,newGNU] at checked
    | some new =>
      have facts := checked
      simp only [certificate,oldGNU,newGNU] at facts
      obtain ⟨_,_,oldValid,newValid⟩ := of_decide_eq_true facts
      rw [query_checked oldGNU oldValid,query_checked newGNU newValid,all_queries checked predicate query]
end ElfDenotation.GNURoleQuery
