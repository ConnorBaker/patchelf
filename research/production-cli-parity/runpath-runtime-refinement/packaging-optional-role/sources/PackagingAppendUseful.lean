import PackagingAppend
namespace ElfDenotation.PackagingAppend
open Growth LocalRoles RoleCore RuntimeSymbolBindings SymbolRunpathChoice RelocationNames
local instance : QueryPolicy := aarch64Names

structure Ready (src : Buffer) (text : Text) where
  queries : RelocationNames.Plan src
  symbols : Context src
  data : PackageVersions.Data
  captured : PackageVersions.captureAt src queries.input=.ok data
  alternatives : (StoredReady symbols text ∧ extra queries data (storedWrites symbols.runtime)=true) ∨
    Nonempty (PlacedPoolChoice.Plan src text (PlacedSymbolChoice.guard symbols (extra queries data)))

def UsefulFor (requested : InsertionContext.WatchPolicy) (src : Buffer) (text : Text) : Prop :=
  Nonempty (Ready src text) ∨
    Nonempty (PackageVersions.PkgRehomeReadyFor requested src text EagerPlaced.policy) ∨
    (requested = .jmprel ∧ Nonempty (PackageVersions.PkgRehomeReady src text EagerPlaced.policy))

def Useful (src : Buffer) (text : Text) : Prop :=
  Nonempty (Ready src text) ∨ Nonempty (PackageVersions.PkgRehomeReady src text EagerPlaced.policy)

theorem choose_ok (ready : Ready src text) :
    ∃ i,choose ready.queries ready.symbols ready.data text=.ok i := by
  obtain ⟨p,c,data,_,choices⟩ := ready
  unfold choose
  dsimp only
  split
  · exact ⟨_,rfl⟩
  · rename_i err failed
    rcases choices with ⟨stored,checked⟩|⟨plan⟩
    · obtain ⟨s,good⟩ := stored_success c stored
      simp only [checked,↓reduceDIte,SharedLoadGeometry.attach_ok _ good,Except.map] at failed
      contradiction
    · obtain ⟨r,built⟩ := PlacedSymbolChoice.useful plan.some
      simp only [built,Bind.bind,Except.bind,Pure.pure,Except.pure]
      exact ⟨_,rfl⟩

theorem pool_ok (a : Ready src text) : ∃ result,pool src text=.ok result := by
  obtain ⟨i,good⟩ := choose_ok a
  obtain ⟨d,removed,_⟩ := sequenceRead a.queries a.symbols a.captured i
  simp only [pool,prepare_plan a.queries,SymbolRunpathChoice.capture_source a.symbols,
    SharedLoadGeometry.attach_ok _ a.captured,good,SharedLoadGeometry.attach_ok _ removed,
    Bind.bind,Except.bind,Pure.pure,Except.pure]
  exact ⟨_,rfl⟩

private theorem rehomeWith_ok
    (a : PackageVersions.PkgRehomeReadyFor requested src text EagerPlaced.policy) :
    ∃ result,rehomeWith requested src text=.ok result := by
  obtain ⟨r,good,_⟩ := PackageVersions.package_sequence_useful a
  simp only [rehomeWith,SharedLoadGeometry.attach_ok _ good,Bind.bind,Except.bind,Pure.pure,Except.pure]
  exact ⟨_,rfl⟩

theorem usefulFor {watchPolicy : InsertionContext.WatchPolicy} (ready : UsefulFor watchPolicy src text) :
    ∃ result,runFor watchPolicy src text=.ok result := by
  cases h : pool src text with
  | ok r => exact ⟨r,by simp [runFor,h]⟩
  | error e =>
    rcases ready with ap|ar
    · obtain ⟨_,yes⟩ := pool_ok ap.some
      simp [h] at yes
    · cases first : rehomeWith watchPolicy src text with
      | ok r => exact ⟨r,by simp [runFor,h,rehomeFor,first]⟩
      | error err =>
        rcases ar with ap|⟨kind,ap⟩
        · obtain ⟨_,good⟩ := rehomeWith_ok ap.some
          simp [first] at good
        · subst watchPolicy
          obtain ⟨r,good⟩ := rehomeWith_ok ap.some
          exact ⟨r,by simp [runFor,h,rehomeFor,first,good]⟩
theorem useful (ready : Useful src text) : ∃ result,run src text=.ok result := by
  apply usefulFor
  rcases ready with h|h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
/-- Inclusion concerns these current definitions, not a historical qualification. -/
theorem useful_runtime (ready : Useful src text) : UsefulFor .jmprel src text := by
  rcases ready with h|h
  · exact Or.inl h
  · exact Or.inr (Or.inr ⟨rfl,h⟩)
end ElfDenotation.PackagingAppend
