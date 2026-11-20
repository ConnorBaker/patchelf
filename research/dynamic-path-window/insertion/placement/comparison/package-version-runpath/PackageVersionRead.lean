import PackageVersionElection
import PackageDefinition
import PackageNeed
namespace ElfDenotation.PackageVersions
open Growth Growth.FormatSpec ScalarDescriptionProbe RuntimeSymbolBindings LocalRoles SharedFormat
open SectionVersions

abbrev Decodes (α : Type) := Buffer → ByteOrder → Versions.Window → Versions.Window → Nat → Except String α

structure PairRead (α : Type) where
  areas : Areas
  runtime : α
  linked : α

def readPair (decode : Decodes α) (src : Buffer) (o : ByteOrder) (areas : Option Areas) :
    Except String (Option (PairRead α)) := do
  let some a := areas | return none
  let rt ← decode src o a.runtimePool a.table a.count
  let link ← decode src o a.linkedPool a.table a.count
  return some ⟨a,rt,link⟩

def pairPermits (permit : Versions.Window → α → List Range → Bool) (data : Option (PairRead α))
    (writes : List Range) :=
  match data with
  | none => true
  | some p => permit p.areas.runtimePool p.runtime writes && permit p.areas.linkedPool p.linked writes

theorem pair_replay (decode : Decodes α) (permit : Versions.Window → α → List Range → Bool)
    (keep : ∀ pool area count val, decode src o pool area count = .ok val → permit pool val writes = true →
      decode dst o pool area count = .ok val)
    (hit : readPair decode src o areas = .ok selected) (safe : pairPermits permit selected writes = true) :
    readPair decode dst o areas = .ok selected := by
  cases areas with
  | none => exact hit
  | some a =>
    unfold readPair at hit ⊢
    cases r : decode src o a.runtimePool a.table a.count with
    | error e => simp [r,Bind.bind,Except.bind] at hit
    | ok rv =>
      cases l : decode src o a.linkedPool a.table a.count with
      | error e => simp [r,l,Bind.bind,Except.bind] at hit
      | ok lv =>
        simp [r,l,Bind.bind,Except.bind,Pure.pure,Except.pure] at hit
        subst selected
        obtain ⟨rs,ls⟩ := (by simpa only [pairPermits,Bool.and_eq_true] using safe : _ ∧ _)
        simp [keep _ _ _ _ r rs,keep _ _ _ _ l ls,Bind.bind,Except.bind,Pure.pure,Except.pure]

abbrev Needs := List Versions.NeedRecord
abbrev Defs := List SelectedVersionDefinitions.Definition
abbrev Data := Option (PairRead Needs) × Option (PairRead Defs)

def readData (src : Buffer) (s : Input) (rows : List Section) : Except String Data := do
  let need ← fromRows src.size s rows .need
  let defn ← fromRows src.size s rows .definition
  return (← readPair PackageNeed.capture src s.order need,← readPair PackageDefinition.capture src s.order defn)

def captureAt (src : Buffer) (s : Input) : Except String Data := do
  readData src s (← readSections src s.order s.header)

def pairMeaning (f : α → β) (data : Option (PairRead α)) :=
  data.map fun p => (f p.runtime, f p.linked)

def observe (src : Buffer) := do
  let data ← captureAt src (← readInput src)
  return (pairMeaning PackageNeed.meaning data.1, pairMeaning PackageDefinition.meaning data.2)

def shtRange (s : Input) : Range := (s.header.shoff.val,s.header.shnum.val*64)
def safe (s : Input) (data : Data) (writes : List Range) :=
  clear [shtRange s] writes && pairPermits PackageNeed.permits data.1 writes &&
    pairPermits PackageDefinition.permits data.2 writes

theorem capture_frame (old : captureAt src s = .ok data)
    (checked : safe s data writes = true) (frame : SymbolRunpathChoice.Framed src dst writes)
    (i : Fin (256^8)) :
    captureAt dst (append s i) = .ok data := by
  obtain ⟨⟨sht,nc⟩,dc⟩ := (by simpa only [safe,Bool.and_eq_true] using checked : (_ ∧ _) ∧ _)
  unfold captureAt at old ⊢
  cases sr : readSections src s.order s.header with
  | error e => simp [sr,Bind.bind,Except.bind] at old
  | ok rows =>
    have dr := SectionSymbolNames.sections_frame sr (Nat.le_of_eq frame.1.symm) (by
      intro x lo hi
      exact (cleared sht (List.mem_singleton_self _) frame.2 x lo hi).symm)
    change (do readData dst (append s i) (← readSections dst s.order s.header)) = _
    simp only [sr,dr,Bind.bind,Except.bind] at old ⊢
    unfold readData at old ⊢
    simp only [frame.1,fromRows_append]
    cases hn : fromRows src.size s rows .need with
    | error e => simp [hn,Bind.bind,Except.bind] at old
    | ok need =>
      cases hd : fromRows src.size s rows .definition with
      | error e => simp [hn,hd,Bind.bind,Except.bind] at old
      | ok defn =>
        cases rn : readPair PackageNeed.capture src s.order need with
        | error e => simp [hn,hd,rn,Bind.bind,Except.bind] at old
        | ok ns =>
          cases rd : readPair PackageDefinition.capture src s.order defn with
          | error e => simp [hn,hd,rn,rd,Bind.bind,Except.bind] at old
          | ok ds =>
            simp [hn,hd,rn,rd,Bind.bind,Except.bind,Pure.pure,Except.pure] at old
            subst data
            have nt := pair_replay PackageNeed.capture PackageNeed.permits
              (fun _ _ _ _ h c => PackageNeed.replay h c (Nat.le_of_eq frame.1.symm) frame.2) rn nc
            have dt := pair_replay PackageDefinition.capture PackageDefinition.permits
              (fun _ _ _ _ h c => PackageDefinition.replay h c (Nat.le_of_eq frame.1.symm) frame.2) rd dc
            simp only [Bind.bind,Except.bind,show (append s i).order=s.order from rfl,nt,dt,Pure.pure,Except.pure]

end ElfDenotation.PackageVersions
