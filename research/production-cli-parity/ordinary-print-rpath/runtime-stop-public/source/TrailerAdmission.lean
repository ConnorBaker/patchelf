import StopTrailer
namespace Patchelf.Research.StopTrailer
open Elf FileTrailer StoredNeeded

def available? (src : ByteArray) (elf : ElfFile) (parts : Input) (ws : Words) :
    Option (PLift (Available src elf parts ws)) := do
  if h : parts.body.data = src.data then
    if fit : (ownership src elf).stop ≤ src.size then
      if license : Licensed src ws ((active src parts).toList.map window) then
        if holes : (active src parts).all (fun r => decide (r.start ≤ r.stop) &&
            !((ownership src elf).ranges.any (fun s => r.start < s.stop && s.start < r.stop))) then
          return ⟨⟨congrArg ByteArray.mk h,fit,license,by
            intro r mem
            simpa using (Array.all_eq_true_iff_forall_mem.mp holes r mem)⟩⟩
  none
end Patchelf.Research.StopTrailer
