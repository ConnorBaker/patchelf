import TracedSymbolNames
import RuntimeSymbolSelection
namespace ElfDenotation.TracedPath
open Growth LocalRoles SymbolObservation RoleCore NameOnly.RuntimeCore RuntimeSymbolBindings

def observe (file : Buffer) := do
  return (← RunpathChoice.observe file, ← RuntimeSymbolSelection.observeNames file)

structure Context (src : Buffer) where
  runtime : Input
  address : Nat
  layout : SectionSymbolNames.Layout
  cells : List Cell
  support : List Nat
  inputRead : readInput src = .ok runtime
  addressRead : RuntimeSymbolSelection.address runtime = .ok address
  valueRead : ((TracedSymbolNames.read src.size address).run src).value = .ok (layout,cells)
  supportRead : support = ((TracedSymbolNames.read src.size address).run src).support
  associated : RuntimeSymbolSelection.check src.size runtime layout = .ok ()

def capture (src : Buffer) : Except String (Context src) := do
  let ⟨s,sr⟩ ← MonadAttach.attach (readInput src)
  let ⟨addr,ar⟩ ← MonadAttach.attach (RuntimeSymbolSelection.address s)
  let out := (TracedSymbolNames.read src.size addr).run src
  let ⟨(layout,cells),r⟩ ← MonadAttach.attach out.value
  let ⟨(),c⟩ ← MonadAttach.attach (RuntimeSymbolSelection.check src.size s layout)
  return ⟨s,addr,layout,cells,out.support,sr,ar,r,rfl,c⟩

theorem capture_source (c : Context src) : capture src = .ok c := by
  cases c with
  | mk s a l cells support sr ar vr sp assoc =>
    subst support
    simp only [capture,SharedLoadGeometry.attach_ok _ sr,SharedLoadGeometry.attach_ok _ ar,
      SharedLoadGeometry.attach_ok _ vr,SharedLoadGeometry.attach_ok _ assoc,
      Bind.bind,Except.bind,Pure.pure,Except.pure]

theorem Context.reads (c : Context src) : SectionSymbolNames.selectAt src c.address = .ok c.layout ∧
    SectionSymbolNames.read src c.layout = .ok c.cells := by
  have read := c.valueRead
  rw [TracedSymbolNames.read_eq] at read
  cases sel : SectionSymbolNames.selectAt src c.address with
  | error e => simp [sel,Bind.bind,Except.bind] at read
  | ok layout =>
    cases cells : SectionSymbolNames.read src layout with
    | error e => simp [sel,cells,Bind.bind,Except.bind] at read
    | ok found =>
      simp only [sel,cells,Bind.bind,Except.bind,Pure.pure,Except.pure,Except.ok.injEq,
        Prod.mk.injEq] at read
      obtain ⟨rfl,rfl⟩ := read
      exact ⟨rfl,cells⟩

theorem Context.names (c : Context src) :
    RuntimeSymbolSelection.observeNames src = .ok (c.cells.map Cell.semanticName) := by
  have actual := RuntimeSymbolSelection.select_of_reads c.inputRead c.addressRead c.reads.1 c.associated
  simp only [RuntimeSymbolSelection.observeNames,actual,c.reads.2,Bind.bind,Except.bind,Pure.pure,Except.pure]

/-- Registered successful read support, derived from this file's actual header and cells. -/
def Safe (c : Context src) (off width : Nat) : Prop := ∀ i ∈ c.support, i < off ∨ off+width ≤ i
instance : Decidable (Safe c off width) := inferInstanceAs (Decidable (∀ i ∈ c.support, i < off ∨ off+width ≤ i))

theorem Context.transport (c : Context src) (same : dst.size = src.size)
    (input : readInput dst = .ok s) (address : RuntimeSymbolSelection.address s = .ok c.address)
    (associated : RuntimeSymbolSelection.check dst.size s c.layout = .ok ())
    (frame : ∀ i ∈ c.support, dst.byte i = src.byte i) :
    ∃ d : Context dst, d.runtime=s ∧ d.address=c.address ∧ d.layout=c.layout ∧ d.cells=c.cells ∧ d.support=c.support := by
  have replay := (TracedSymbolNames.read src.size c.address).replay src dst _ c.valueRead same.ge
    (fun i mem => (frame i (c.supportRead.symm ▸ mem)).symm)
  refine ⟨⟨s,c.address,c.layout,c.cells,c.support,input,address,?_,?_,associated⟩,rfl,rfl,rfl,rfl,rfl⟩
  · rw [same,congrArg Outcome.value replay]; exact c.valueRead
  · rw [same,replay]; exact c.supportRead

end ElfDenotation.TracedPath
