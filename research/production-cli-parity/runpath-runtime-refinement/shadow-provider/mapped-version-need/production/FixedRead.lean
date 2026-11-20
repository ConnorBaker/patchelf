import StringReads
namespace Patchelf.Elf.NeededReplacement
open ClassView Patchelf.Research.VerdefPath

/-- For any output realizing the bytes at a fixed field and retaining a fixed
    observation, the two requests agree at every shared physical byte. -/
theorem fixed_read_agrees {src out requested : ByteArray} (field watch : Span)
    (fieldFits : field.pos+field.len ≤ out.size)
    (watchFits : watch.pos+watch.len ≤ out.size)
    (sourceFits : watch.pos+watch.len ≤ src.size)
    (wrote : field.bytes out = requested) (retained : watch.bytes out = watch.bytes src)
    (i j : Nat) (inField : i < field.len) (inWatch : j < watch.len)
    (atSame : field.pos+i = watch.pos+j) :
    requested[i]? = src[watch.pos+j]? := by
  rw [← wrote,pool_byte field fieldFits i inField,atSame,← pool_byte watch watchFits j inWatch,
    retained,pool_byte watch sourceFits j inWatch]

end Patchelf.Elf.NeededReplacement
#print axioms Patchelf.Elf.NeededReplacement.fixed_read_agrees
