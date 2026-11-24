import ForceStage
import Batteries.Tactic.OpenPrivate
open Editor Header Dynamic FileReading
open private Image Image.ps Image.pool Image.strtab Image.references Image.editReads
  image hasProgram pathRetirement assign require from Editor.Dynamic

/-- Every source preparation already admitted by the original fitting/REPLACE proof runs
    the ordinary source program and delivers its original assignments. -/
theorem previousSelection (src : ByteArray) (req : Request)
    (input : image src = .ok v) (refs : Image.references v src = .ok rs) (program : hasProgram (Image.ps v) = true)
    (reads : Image.editReads v src rs req = .ok support)
    (retire : pathRetirement v src support.2 rs req false = .ok clean)
    (chosen : assign (format src) (emit (Image.pool v) clean) rs req false = .ok (pool,indices))
    (unmarked : cacheMarker src = false) (permitted : preserves src support.2 indices = true) :
    prepareNames src req false = .ok ⟨v,rs,support,clean,pool,indices,input,refs,reads,retire⟩ := by
  simp only [prepareNames,witness_ok input,bind,Except.bind,witness_ok refs,program,Bool.true_or,
    require,ite_true,pure,Except.pure,witness_ok reads,witness_ok retire,chosen,unmarked,
    Bool.not_false,Bool.or_true,permitted]

namespace Previous

/-- Original selectors and resources determine the role words and the old pool assignment. -/
structure Stage (src : ByteArray) (request : Request) where
  v : Image
  rs : List Reference
  support : MemorySupport × List Area
  clean : Writes
  tags : Writes
  input : image src = .ok v
  references : Image.references v src = .ok rs
  program : hasProgram (Image.ps v) = true
  reads : Image.editReads v src rs request = .ok support
  retired : pathRetirement v src support.2 rs request false = .ok clean
  uncached : cacheMarker src = false
  permitted : Header.preserves src support.2 tags = true
  indexes : assign (format src) (emit (Image.pool v) clean) rs request false = .ok (emit (Image.pool v) clean,tags)
  size : (emit (Image.pool v) clean).size = (Image.pool v).size

def Stage.writes (s : Stage src req) := s.tags ++ s.clean.map fun (i,b) => ((Image.strtab s.v).file.pos + i,b)

def Stage.updated (q : Stage src req) : {p : FitPath.Stage src req //
    FitPath.select src req = some p ∧ p.writes = q.writes} := by
  have ready := previousSelection src req q.input q.references q.program q.reads q.retired q.indexes q.uncached q.permitted
  let p : NameInputs src req false := ⟨q.v,q.rs,q.support,q.clean,emit (Image.pool q.v) q.clean,q.tags,
    q.input,q.references,q.reads,q.retired⟩
  change prepareNames src req false = .ok p at ready
  have size : p.pool.size = (Image.pool p.v).size := q.size
  exact ⟨⟨p,ready,size⟩,by simp [FitPath.select,witness_ok ready,Except.toOption,verified,size],rfl⟩
end Previous
