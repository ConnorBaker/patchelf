import NumericRetainedContext
namespace ElfDenotation.TypedGapInsertion.ContextReads
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore SharedDocument
open NameOnly.RuntimeCore SectionVersions GapInsertion UsefulConstruction NamedSectionTable

private def span? (before : DirectBoundary.Boundary src) (rw rx : Program) (wi ri b pSize a n o : Nat) :=
  decide (sourceOffsets before.image.programs rw rx wi ri b pSize a n = [o] ∧ a+n ≤ 2^64 ∧ o+n ≤ src.size)

private def clear? (before : DirectBoundary.Boundary src) (pairs : List (Nat × Nat)) (d p : Location) (o n : Nat) :=
  let apart := fun a width => decide (a+width ≤ o ∨ o+n ≤ a)
  decide (o+n ≤ src.size) && apart before.image.header.phoff.val (before.image.programs.length*56) &&
    (pairs.all fun q => apart q.1 8) && apart d.offset d.size && apart p.offset p.size

def numericWindow? (src : Buffer) (before : DirectBoundary.Boundary src) (mode : RequestedEffects.PathMode) (path : Text)
    (rx rw relro : Program) (ri wi li di sym got ss ps : Nat) (watch : InsertionContext.Watch)
    (wr gr : Section) (name : Text) : Bool :=
  letI : DecidableEq Section := (Schema.interpret .little (sectionTable .elf64)).symm.decidableEq
  let b := sourceBacking true src before mode path rw relro wi li
  let pSize := requestedPoolSize before mode path
  let d := dynamicPlace rw b (requestedDynamicSize before mode path)
  let p := poolPlace rx pSize
  let pairs := (sourceFields true src before mode path rx rw relro ri wi li di sym got ss ps).drop 17
  let rs := ownedRows before d p
  decide (rs.filter (watchRow watch) = [wr] ∧ 0 < watch.size ∧
    (rs.zip before.image.sections.names).filter gotName = [(gr,name)] ∧ field gr .offset = got ∧
    rs.filter codeRow = before.image.sections.rows.filter codeRow) &&
  span? before rw rx wi ri b pSize watch.address watch.size (field wr .offset) &&
  clear? before pairs d p (field wr .offset) watch.size &&
  span? before rw rx wi ri b pSize (field gr .address) 8 got &&
  (List.finRange 8).all (fun i => numericPoint before pairs d p (got+i.val) (some (got,d.address))) &&
  decide (ri ≠ wi) && (before.image.sections.rows.filter codeRow).all fun r =>
    span? before rw rx wi ri b pSize (field r .address) (field r .fileSize) (field r .offset) &&
    clear? before pairs d p (field r .offset) (field r .fileSize) &&
    decide (rx.address.val ≤ field r .address ∧ field r .address+field r .fileSize ≤ rx.address.val+(rx.fileSize.val+pSize))

theorem numericWindow?_iff (c : PlacementConditions true src before mode path rx rw relro dyn ri wi li di sym got ss ps) :
    numericWindow? src before mode path rx rw relro ri wi li di sym got ss ps watch wr gr name = true ↔
    WindowGeometry c watch wr gr name := by
  let inst : DecidableEq Section := (Schema.interpret .little (sectionTable .elf64)).symm.decidableEq
  let b := sourceBacking true src before mode path rw relro wi li
  let pSize := requestedPoolSize before mode path
  let pairs := (sourceFields true src before mode path rx rw relro ri wi li di sym got ss ps).drop 17
  have m (a n o : Nat) : span? before rw rx wi ri b pSize a n o = true ↔ MappedSpan c a n o := by
    simp only [span?,decide_eq_true_eq]
    exact ⟨fun ⟨a,b,c⟩ => ⟨a,b,c⟩,fun ⟨a,b,c⟩ => ⟨a,b,c⟩⟩
  have cl (o n : Nat) : clear? before pairs (versionLocations c).1 (versionLocations c).2 o n = true ↔
      ClearFor c ⟨o,n⟩ := by
    simp only [clear?,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
    exact ⟨fun ⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩ => ⟨a,b,c,d,e⟩,fun ⟨a,b,c,d,e⟩ => ⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩⟩
  unfold numericWindow?
  dsimp only
  change (decide _ && span? _ _ _ _ _ b pSize _ _ _ && clear? _ pairs (versionLocations c).1 (versionLocations c).2 _ _ &&
    span? _ _ _ _ _ b pSize _ _ _ && _ && _ && (before.image.sections.rows.filter codeRow).all (fun r =>
      span? _ _ _ _ _ b pSize _ _ _ && clear? _ pairs (versionLocations c).1 (versionLocations c).2 _ _ && decide _)) = true ↔ _
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_finRange,true_implies,m,cl]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨a,b,c,d,e⟩,f⟩,g⟩,h⟩,i⟩,j⟩,k⟩
    exact ⟨a,b,c,d,e,f,g,h,i,j,fun x hx => ⟨(k x hx).1.1,(k x hx).1.2,(k x hx).2⟩⟩
  · rintro ⟨a,b,c,d,e,f,g,h,i,j,k⟩
    exact ⟨⟨⟨⟨⟨⟨⟨a,b,c,d,e⟩,f⟩,g⟩,h⟩,i⟩,j⟩,fun x hx => ⟨⟨(k x hx).1,(k x hx).2.1⟩,(k x hx).2.2⟩⟩
end ElfDenotation.TypedGapInsertion.ContextReads
