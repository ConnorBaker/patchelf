import PathConstruction
import Complete
open Editor Header Dynamic FileReading
open private Image Image.pool Image.ps Image.strtab Image.references Image.editReads Image.operands
  Reference Reference.toOperand Operand Operand.role Operand.index Operand.width Role.isPath
  image hasProgram assign pathRetirement from Editor.Dynamic
open private refsIn graph from Roster
namespace FitPath
theorem got {action : Except String α} (h : action = .ok x) :
    (witness action).toOption = some ⟨x,h⟩ := by subst action;rfl

theorem yes {p : Prop} [Decidable p] (h : p) : verified p = some ⟨h⟩ := by simp [verified,h]

theorem selected (s : Stage src request) : select src request = some s := by
  obtain ⟨v,rs,support,clean,tags,input,refs,program,reads,retired,cache,pres,indexes,size⟩ := s
  simp only [select,got input,got refs,yes program,got reads,got retired,got indexes,yes rfl,yes (And.intro cache (And.intro pres size)),
    bind,Option.bind,pure]

theorem originalSelection {src path old pre post : ByteArray} {n : Nat} {v : Image} {rs : List Reference}
    {ops : List Operand} {support : MemorySupport × List Area}
    (fits : path.size < min n old.size ∨ old.size ≤ n ∧ path.size = old.size) (clean : 0 ∉ path.data)
    (prior : Image.pool v = pre ++ old.push 0 ++ post)
    (input : image src = .ok v) (program : hasProgram (Image.ps v) = true)
    (cache : cacheMarker src = false) (nums : Image.operands v src = .ok ops)
    (references : Image.references v src = .ok rs)
    (reads : Image.editReads v src rs (setSearchPath false path) = .ok support)
    (covered : ∀ op ∈ ops, Fit.Covered pre (min n old.size) op)
    (width : ∀ op ∈ ops, Role.isPath (Operand.role op) = true → pre.size < 256^Operand.width op)
    (retire : pathRetirement v src support.2 rs (setSearchPath false path) false =
      .ok [(pre.size,StringPool.fillPath old path n)]) :
    ∃ s : Stage src (setSearchPath false path), select src (setSearchPath false path) = some s ∧
      s.v = v ∧ s.rs = rs ∧ s.support = support ∧ s.clean = [(pre.size,StringPool.fillPath old path n)] ∧ s.tags = [] := by
  let raw := StringPool.fillPath old path n
  let ws := [(pre.size,raw)]
  have decoded : refsIn (Image.pool v) ops = .ok rs := by
    change (do refsIn (Image.pool v) (← Image.operands v src)) = _ at references
    simpa only [nums,bind,Except.bind] using references
  have pool : emit (Image.pool v) ws = pre ++ raw ++ post := by
    rw [prior]; exact StringPool.fillPath_copy pre old path post n
  have assignment := Fit.assignSame (emit (Image.pool v) ws) (format src) rs path false clean (by
    intro r hr isPath
    have member : Reference.toOperand r ∈ ops := ((graph ..).mp decoded).1 ▸ List.mem_map_of_mem hr
    have c := covered _ member
    simp only [Fit.Covered,isPath,ite_true] at c
    rw [pool,c.2];exact ⟨c.1,StringPool.fillPath_reads _ _ _ _ _ fits clean,width _ member isPath⟩)
  have size : (emit (Image.pool v) ws).size = (Image.pool v).size := by rw [pool,prior];simp [raw]
  let s : Stage src (setSearchPath false path) := ⟨v,rs,support,ws,[],input,references,program,reads,retire,
    cache,rfl,assignment,size⟩
  exact ⟨s,selected s,rfl,rfl,rfl,rfl,rfl⟩
end FitPath
