import RuntimeSymbolBindings
import OrderedDynamicDecode
import SymbolChoiceSource
namespace ElfDenotation.CommonRemoval
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore SharedDocument DirectBoundary
open NameOnly.RuntimeCore RuntimeSymbolBindings RuntimeTrailingRemoval SharedDynamicFormat UsefulConstruction

def filtered (p : Payload) : Payload :=
  ⟨p.rows.filter retained,p.pool,p.entries.filter (retained ·.row)⟩

def updated (s : Input) : Input := {s with rows := s.rows.filter retained}

theorem stages (success : readInput src = .ok s) :
    runtimeHeader src = .ok (s.order,s.header) ∧ readPrograms src s.order s.header = .ok s.programs ∧
    s.programs.filter (fun p => p.kind.val == 2) = [s.owner] ∧
    readDynamic src s.order s.programs = .ok s.rows := by
  unfold readInput at success
  cases hd : runtimeHeader src with
  | error => simp [hd,Bind.bind,Except.bind] at success
  | ok pair =>
    obtain ⟨o,h⟩ := pair
    cases ps : readPrograms src o h with
    | error => simp [hd,ps,Bind.bind,Except.bind] at success
    | ok programs =>
      simp only [hd,ps,Bind.bind,Except.bind] at success
      split at success <;> try contradiction
      rename_i own chosen
      cases dyn : readDynamic src o programs <;> simp_all [Pure.pure,Except.pure]
      cases success
      exact ⟨⟨rfl,rfl⟩,ps,chosen,dyn⟩

theorem headerTables (input : readInput src = .ok s)
    (sz : dst.size = src.size) (headerFits : 64 ≤ src.size) (start : 64 ≤ off)
    (pht : Apart s.header.phoff.val (s.header.phnum.val*56) off width)
    (frame : ∀ i, i < off ∨ off+width ≤ i → dst.byte i = src.byte i) :
    runtimeHeader dst = .ok (s.order,s.header) ∧ readPrograms dst s.order s.header = .ok s.programs := by
  obtain ⟨head,programs,_,_⟩ := stages input
  have head' := header_frame head sz headerFits (fun i => frame i.val (Or.inl (i.isLt.trans_le start)))
  exact ⟨head',table_frame head head' programs (by
    intro i hi j
    have hj : j.val < 56 := j.isLt
    apply frame
    rcases pht with h|h <;> omega)⟩

/-- Raw target evidence suffices to re-elect runtime input from the new header. -/
theorem input_of_runtime (input : readInput src = .ok s) (head : runtimeHeader dst = .ok (s.order,s.header))
    (ps : readPrograms dst s.order s.header = .ok s.programs)
    (rows : p.rows = s.rows) (new : runtime dst = .ok (filtered p)) :
    readInput dst = .ok (updated s) := by
  have de : decode owners dst s.order s.programs = .ok (filtered p) := by
    simpa only [runtime,head,ps,Bind.bind,Except.bind] using new
  have dyn := (decode_sound owners de).1
  apply of_reads head ps (stages input).2.2.1
  simpa only [filtered,rows] using dyn
end ElfDenotation.CommonRemoval
