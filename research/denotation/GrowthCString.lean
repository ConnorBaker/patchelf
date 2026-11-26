import GrowthRead
import Strings

namespace ElfDenotation.Growth

def cstringAt (base size index : Nat) : GrowRead (List UInt8) := do
  GrowRead.require (index < size) "string reference outside DT_STRSZ"
  let bytes ← GrowRead.readSpan (⟨base+index⟩ : Span (size-index))
  let list := (List.finRange (size-index)).map bytes
  let text := cstringBytes list
  GrowRead.require (text.length < list.length) "unterminated dynamic string"
  return text

end ElfDenotation.Growth
