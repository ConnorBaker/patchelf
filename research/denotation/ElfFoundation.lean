import Field

namespace ElfDenotation
open ScalarDescriptionProbe

abbrev Check := Except String

def require [Monad m] [MonadExceptOf String m] (p : Bool) (message : String) : m Unit :=
  if p then pure () else throw message

structure Segment where
  (kind flags fileOffset virtualAddress fileSize memorySize : Nat)
  deriving Repr, BEq, DecidableEq, Inhabited

def mapped (segments : Array Segment) (address width : Nat) : Check Nat := do
  let candidates := segments.filter fun s => s.kind == 1 &&
    s.virtualAddress ≤ address && address + width ≤ s.virtualAddress+s.fileSize
  require (candidates.size == 1) "virtual range has no unique file-backed LOAD mapping"
  let s := candidates[0]!
  return s.fileOffset + (address-s.virtualAddress)

structure ByteString where
  data : List UInt8
  clean : ∀ x ∈ data, x ≠ 0

def ByteString.checked (data : List UInt8) : Option ByteString :=
  -- Pin the bounded algorithm: the RC's UInt8 forall instance otherwise
  -- enumerates the byte domain and repeatedly searches the request list.
  letI : Decidable (∀ x ∈ data, x ≠ 0) :=
    List.decidableBAll (fun x : UInt8 => x ≠ 0) data
  if h : ∀ x ∈ data, x ≠ 0 then some ⟨data,h⟩ else none

end ElfDenotation
