module

@[expose] public section
namespace Patchelf.Elf

/-- Replace or scrub an exclusive source range. A longer replacement receives
a separately allocated string and leaves only the scrubbed old range here. -/
def rewritePathRange (pool : ByteArray) (start stop : Nat) (new : ByteArray) : ByteArray := Id.run do
  let mut bytes := pool
  for i in [start:stop] do bytes := bytes.set! i 88
  if new.size ≤ stop - start then
    bytes := new.copySlice 0 bytes start new.size
    bytes := bytes.set! (start + new.size) 0
  return bytes

end Patchelf.Elf
