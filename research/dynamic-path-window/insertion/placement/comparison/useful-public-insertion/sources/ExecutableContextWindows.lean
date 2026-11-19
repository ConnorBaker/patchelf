import SourceContextWindows
namespace ElfDenotation.TypedGapInsertion.ContextReads
open Growth Growth.FormatSpec NameOnly.RuntimeCore SharedDocument LocalRoles RoleCore ScalarDescriptionProbe SectionVersions
private def sectionEq : DecidableEq Section :=
  (Schema.interpret .little (sectionTable .elf64)).symm.decidableEq

def windowProfile? (src : Buffer) (w : ProgramSchedule src.size) (ps : List Program)
    (order : ByteOrder) (root : UInt64) (beforeRows placed : List Section) (names : List Text)
    (watch : InsertionContext.Watch) (wr gr : Section) (name : Text) (got : Nat) : Bool :=
  letI := sectionEq
  decide (placed.filter (watchRow watch) = [wr] ∧ 0 < watch.size ∧
    (placed.zip names).filter gotName = [(gr,name)] ∧ field gr .offset = got ∧
    placed.filter codeRow = beforeRows.filter codeRow) &&
  window? src w ps watch.address watch.size (field wr .offset) (fun i => src.byte (field wr .offset+i.val)) &&
  window? src w ps (field gr .address) 8 got ((scalar64 order).symm root) &&
  (beforeRows.filter codeRow).all (codeRow? src w ps)

theorem windowProfile?_iff :
    windowProfile? src w ps order root beforeRows placed names watch wr gr name got = true ↔
      WindowProfile src w ps order root beforeRows placed names watch wr gr name got := by
  simp only [windowProfile?,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨⟨a,b,c,d,e⟩,f⟩,g⟩,h⟩
    exact ⟨a,b,c,d,e,f,g,h⟩
  · rintro ⟨a,b,c,d,e,f,g,h⟩
    exact ⟨⟨⟨⟨a,b,c,d,e⟩,f⟩,g⟩,h⟩
end ElfDenotation.TypedGapInsertion.ContextReads
