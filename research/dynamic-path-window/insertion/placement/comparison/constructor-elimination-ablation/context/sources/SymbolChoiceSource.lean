import RuntimeSymbolSelection
import SymbolDataClear

namespace ElfDenotation.SymbolRunpathChoice
open Growth LocalRoles RoleCore SymbolObservation NameOnly.RuntimeCore RuntimeSymbolBindings
open RuntimeTrailingRemoval

/-- Observations and evidence all come from the input file. -/
structure Context (src : Buffer) where
  runtime : Input
  address : Nat
  layout : SectionSymbolNames.Layout
  cells : List Cell
  inputRead : readInput src = .ok runtime
  addressRead : RuntimeSymbolSelection.address runtime = .ok address
  sectionRead : SectionSymbolNames.selectAt src address = .ok layout
  associated : RuntimeSymbolSelection.check src.size runtime layout = .ok ()
  cellsRead : SectionSymbolNames.read src layout = .ok cells

def capture (src : Buffer) : Except String (Context src) := do
  let ⟨s,sr⟩ ← MonadAttach.attach (readInput src)
  let ⟨addr,ar⟩ ← MonadAttach.attach (RuntimeSymbolSelection.address s)
  let ⟨l,lr⟩ ← MonadAttach.attach (SectionSymbolNames.selectAt src addr)
  let ⟨(),c⟩ ← MonadAttach.attach (RuntimeSymbolSelection.check src.size s l)
  let ⟨cells,cr⟩ ← MonadAttach.attach (SectionSymbolNames.read src l)
  return ⟨s,addr,l,cells,sr,ar,lr,c,cr⟩

theorem capture_source (c : Context src) : capture src = .ok c := by
  cases c with
  | mk s a l cells sr ar lr eq cr =>
    simp only [capture,SharedLoadGeometry.attach_ok _ sr,SharedLoadGeometry.attach_ok _ ar,
      SharedLoadGeometry.attach_ok _ lr,SharedLoadGeometry.attach_ok _ eq,
      SharedLoadGeometry.attach_ok _ cr,Bind.bind,Except.bind,Pure.pure,Except.pure]

abbrev Ranges := List (Nat × Nat)
def slot (s : Input) := s.owner.offset.val+s.rows.length*16
def storedWrites (s : Input) : Ranges := [(slot s,16)]
def freshWrites (s : Input) (pool : SharedDynamicFormat.PoolData) (text : Text) : Ranges :=
  (SingleSourceNewText.textPosition pool text,text.val.length+1) :: storedWrites s

/-- Source SHT, symbol rows and the selected names through their first NUL. -/
def clear (c : Context src) (writes : Ranges) : Bool :=
  writes.all (fun r => decide (Apart c.runtime.header.shoff.val
    (c.runtime.header.shnum.val*64) r.1 r.2)) &&
  dataClear c.layout.poolOffset c.layout.offset c.layout.count c.cells writes

def Framed (src dst : Buffer) (writes : Ranges) : Prop :=
  dst.size = src.size ∧ ∀ i, (∀ w ∈ writes, i < w.1 ∨ w.1+w.2 ≤ i) → dst.byte i = src.byte i

/-- The caller observes tagged path references and ordered semantic names, including NoName. -/
def observe (file : Buffer) := do
  return (← RunpathChoice.observe file, ← RuntimeSymbolSelection.observeNames file)

def Effect (src dst : Buffer) (text : Text) : Prop :=
  ∃ retained names, observe src = .ok (([],retained),names) ∧
    observe dst = .ok (([(29,text)],retained),names)

structure Transport (c : Context src) (idx : Fin (256^8)) (dst : Buffer) where
  current : Context dst
  runtime : current.runtime = append c.runtime idx
  layout : current.layout = c.layout
  cells : current.cells = c.cells

theorem Context.finish (c : Context src) (ok : clear c writes = true)
    (frame : Framed src dst writes)
    (input : readInput dst = .ok (append c.runtime idx))
    (paths : RunpathChoice.Effect src dst text) :
    Effect src dst text ∧ Nonempty (Transport c idx dst) := by
  obtain ⟨shtClear,data⟩ := Bool.and_eq_true_iff.mp ok
  have grows := frame.1.ge
  have old := RuntimeSymbolSelection.select_of_reads c.inputRead c.addressRead c.sectionRead c.associated
  have section' := SectionSymbolNames.selectAt_frame (head_of_input c.inputRead)
    (by simpa only [append] using head_of_input input) c.sectionRead grows (by
      intro i lo hi
      symm
      apply frame.2
      intro w hw
      have away := of_decide_eq_true (List.all_eq_true.mp shtClear w hw)
      rcases away with left|right <;> omega)
  have new := RuntimeSymbolSelection.select_after input c.addressRead section' c.associated frame.1
  have cells' := readCells_of_clear src dst _ _ _ _ _ _ writes c.cellsRead grows (RuntimeSymbolSelection.poolFits_of_check c.associated) data frame.2
  obtain ⟨retained,before,after⟩ := paths
  refine ⟨⟨retained,c.cells.map Cell.semanticName,?_,?_⟩,?_⟩
  · simp only [observe,RuntimeSymbolSelection.observeNames,before,old,c.cellsRead,
      Bind.bind,Except.bind,Pure.pure,Except.pure]
  · change SectionSymbolNames.read dst c.layout = .ok c.cells at cells'
    simp only [observe,RuntimeSymbolSelection.observeNames,after,new,cells',
      Bind.bind,Except.bind,Pure.pure,Except.pure]

  · exact ⟨⟨⟨append c.runtime idx,c.address,c.layout,c.cells,input,
      (RuntimeSymbolSelection.address_append ..).trans c.addressRead,section',by
        rw [frame.1,RuntimeSymbolSelection.check_append]; exact c.associated,cells'⟩,rfl,rfl,rfl⟩⟩

end ElfDenotation.SymbolRunpathChoice
