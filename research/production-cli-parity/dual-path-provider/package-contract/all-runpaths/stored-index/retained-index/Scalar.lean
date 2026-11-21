import Stored
open Patchelf.Elf ClassView StoredNeeded PackageRpath.Stored
def site (a b : ByteArray) (n := 1) : Site := ⟨false,⟨0,n⟩,⟨a⟩,⟨b⟩⟩
def bytes (xs : List UInt8) := ByteArray.mk xs.toArray
def check (s : Site) (w : ByteArray) (i : Nat) (low kept : Option Nat) :=
  s.choose (w,w) == low && choose s w i == kept
#guard check (site (bytes [0,97,98,0,98,0]) (bytes [0,120,98,0,98,0])) "b".toUTF8 4 (some 2) (some 4)
#guard check (site (bytes [0,97,0]) (bytes [0,97,0])) .empty 2 (some 0) (some 2)
#guard check (site .empty .empty) .empty 0 none none
#guard check (site (bytes [120]) (bytes [120])) "x".toUTF8 0 none none
#guard check (site (bytes [120,0]) (bytes [120,0])) (bytes [120,0]) 0 none none
def many := ByteArray.mk (Array.replicate 256 0 ++ #[120,0])
#guard check (site many many) "x".toUTF8 0 none none
-- A fabricated 'current' bypasses the width bound. A decoded 1-byte cell cannot equal 256.
#guard check (site many many) "x".toUTF8 256 none (some 256)
#guard index ⟨false,false⟩ (encode ⟨false,false⟩ 1 256) == 0
#guard (encode ⟨false,false⟩ 2 328).data == #[72,1]
#guard (encode ⟨false,true⟩ 2 328).data == #[1,72]
#guard index ⟨false,true⟩ (encode ⟨false,true⟩ 2 328) == 328
