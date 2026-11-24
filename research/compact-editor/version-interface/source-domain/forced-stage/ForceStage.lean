import ResidentNames
import FileReading
open Editor Header Dynamic FileReading
open private Image Image.ps Image.strtab Image.pool Image.dynamic Image.references Image.editReads
  image hasProgram pathRetirement assign place require Reference Reference.name Reference.toOperand
  Operand Operand.role Operand.offset Operand.index Operand.width Role.isPath readings windows keepDynamicObjects from Editor.Dynamic
open private role idx spelling from Resident

namespace FitPath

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

def select (src : ByteArray) (request : Request) : Option (Stage src request) := do
  let ⟨v,input⟩ ← (witness (image src)).toOption
  let ⟨rs,refs⟩ ← (witness (Image.references v src)).toOption
  let ⟨program⟩ ← verified (hasProgram (Image.ps v) = true)
  let ⟨support,memory⟩ ← (witness (Image.editReads v src rs request)).toOption
  let ⟨clean,retired⟩ ← (witness (pathRetirement v src support.2 rs request false)).toOption
  let pool := emit (Image.pool v) clean
  let ⟨(assigned,tags),assignment⟩ ← (witness (assign (format src) pool rs request false)).toOption
  let ⟨same⟩ ← verified (assigned = pool)
  let ⟨resources⟩ ← verified (cacheMarker src = false ∧ Header.preserves src support.2 tags = true ∧ pool.size = (Image.pool v).size)
  return ⟨v,rs,support,clean,tags,input,refs,program,memory,retired,resources.1,resources.2.1,
    (by simpa only [same] using assignment), resources.2.2⟩

end FitPath
