import GroupFile
open Patchelf Elf ClassView StoredNeeded
namespace OsAbiCheck

def qualifiedBytes (src text : ByteArray) (force : Bool) (code : UInt8) : Except String ByteArray := do
  let r ← source src text force code
  pure (emit (src.set! 7 code) r.p.source.ws)

theorem result_bytes (src text : ByteArray) (force : Bool) (code : UInt8) :
    Subtype.val <$> verifiedFile src text force code = qualifiedBytes src text force code := by
  unfold verifiedFile qualifiedBytes
  cases source src text force code <;> rfl

end OsAbiCheck
#print axioms OsAbiCheck.result_bytes
