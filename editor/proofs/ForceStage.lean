import FileReading
open Editor Header Dynamic FileReading
open private Image Image.ps Image.strtab Image.pool Image.dynamic Image.references Image.editReads
  image hasProgram pathRetirement assign place require Reference Reference.name Reference.toOperand
  Operand Operand.role Operand.offset Operand.index Operand.width Role.isPath readings windows keepDynamicObjects from Editor.Dynamic

namespace FitPath

/-- Original selectors and resources determine the role words and the old pool assignment. -/
structure Stage (src : ByteArray) (request : Request) extends NameAssignment src request false where
  program : hasProgram (Image.ps v) = true
  uncached : cacheMarker src = false
  permitted : Header.preserves src support.2 tags = true
  fits : pool = emit (Image.pool v) clean
  size : (emit (Image.pool v) clean).size = (Image.pool v).size

def Stage.writes (s : Stage src req) := s.tags ++ s.clean.map fun (i,b) => ((Image.strtab s.v).file.pos + i,b)

def select (src : ByteArray) (request : Request) : Option (Stage src request) := do
  let a ← (nameAssignment src request false).toOption
  let ⟨program⟩ ← verified (hasProgram (Image.ps a.v) = true)
  let pool := emit (Image.pool a.v) a.clean
  let ⟨fits⟩ ← verified (a.pool = pool)
  let ⟨ok⟩ ← verified (cacheMarker src = false ∧ Header.preserves src a.support.2 a.tags = true ∧ pool.size = (Image.pool a.v).size)
  return ⟨a,program,ok.1,ok.2.1,fits,ok.2.2⟩

end FitPath
