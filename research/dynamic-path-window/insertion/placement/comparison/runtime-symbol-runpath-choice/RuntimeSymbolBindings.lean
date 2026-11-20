import RunpathChoice
import SingleSourceFrame
namespace ElfDenotation.RuntimeSymbolBindings
open Growth Growth.FormatSpec ScalarDescriptionProbe NameOnly.RuntimeCore LocalRoles SharedDynamicFormat

structure Input where
  order : ByteOrder
  header : HeaderValues .elf64
  programs : List Program
  owner : Program
  rows : List NameOnly.RuntimeCore.Dynamic

def readInput (file : Buffer) : Except String Input := do
  let (o,h) ← runtimeHeader file
  let ps ← readPrograms file o h
  let [owner] := ps.filter (fun p => p.kind.val == 2) | throw "requires one PT_DYNAMIC"
  return ⟨o,h,ps,owner,← readDynamic file o ps⟩

theorem of_reads (hh : runtimeHeader file = .ok (o,h))
    (hp : readPrograms file o h = .ok ps)
    (ho : ps.filter (fun p => p.kind.val == 2) = [owner])
    (hd : readDynamic file o ps = .ok rows) :
    readInput file = .ok ⟨o,h,ps,owner,rows⟩ := by
  simp [readInput,hh,hp,ho,hd,Bind.bind,Except.bind,Pure.pure,Except.pure]

theorem head_of_input (got : readInput file = .ok s) :
    runtimeHeader file = .ok (s.order,s.header) := by
  unfold readInput at got
  cases h : runtimeHeader file with
  | error err => simp [h,Bind.bind,Except.bind] at got
  | ok pair =>
    obtain ⟨o,eh⟩ := pair
    cases ps : readPrograms file o eh with
    | error err => simp [h,ps,Bind.bind,Except.bind] at got
    | ok programs =>
      simp only [h,ps,Bind.bind,Except.bind] at got
      split at got
      · rename_i owner eqn
        cases rd : readDynamic file o programs <;> simp_all [Except.pure,Pure.pure]
        cases got
        exact ⟨rfl,rfl⟩
      · contradiction

def append (s : Input) (idx : Fin (256^8)) : Input :=
  {s with rows := s.rows ++ [RuntimeSlot.pathRow idx]}

/-- The invariant contains the metadata actually used by both selectors; only RUNPATH is added. -/
def Appended (src dst : Buffer) : Prop :=
  ∃ s i, readInput src = .ok s ∧ readInput dst = .ok (append s i)

theorem selectors (s : Input) (idx : Fin (256^8)) (tag : Nat) (other : tag ≠ 29) :
    selector (append s idx).rows tag = selector s.rows tag := by
  have ne : (29:Nat) ≠ tag := Ne.symm other
  have miss : ((RuntimeSlot.pathRow idx).1.val == tag) = false := beq_eq_false_iff_ne.mpr ne
  simp [append,selector,List.filter_append,miss]

end ElfDenotation.RuntimeSymbolBindings
