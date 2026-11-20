import Patchelf.Elf.MappedRequirements
open Patchelf.Elf ClassView StoredNeeded VersionReference
private def b := String.toUTF8
private def fmt : Format := ⟨false,false⟩
private def symbol := ByteArray.mk #[0,0,0,0,0,0,0,0,0,0,0,0,18,0,0,0]
private def reqs (other := 58) (hash := 5941281) (name := "VER_1") : List Requirement :=
  [(b "lib.so",[(5941281,0,8,(b "VER_1",b "VER_1")),(hash,2,other,(b name,b name))])]
private def bind (r : List Requirement) (i : Nat) (s := symbol) (allow := true) :=
  binding fmt r [] s 0 i allow
private def check (s : String) (v : Bool) : IO Unit := do
  unless v do throw (IO.userError s)
  IO.println s!"PASS {s}"
def main : IO Unit := do
  check "equivalent-index" (bind (reqs) 8 == bind (reqs) 58)
  check "reference-high-bit-is-masked" (bind (reqs) 8 == bind (reqs) 0x8008)
  check "auxiliary-hidden-is-distinct" (!(bind (reqs 0x803a) 8 == bind (reqs 0x803a) 58))
  check "name-is-observed" (!(bind (reqs 58 5941281 "VER_2") 8 == bind (reqs 58 5941281 "VER_2") 58))
  check "hash-is-observed" (!(bind (reqs 58 5941282) 8 == bind (reqs 58 5941282) 58))
  check "provider-is-observed" (!(request (reqs) [] 8 == request [(b "other.so",[(5941281,0,8,(b "VER_1",b "VER_1"))])] [] 8))
  check "special-indices-remain-distinct" (!(bind (reqs) 0 == bind (reqs) 1))
  check "defined-symbol-keeps-index" (!(bind (reqs) 8 (symbol.set! 14 1) == bind (reqs) 58 (symbol.set! 14 1)))
  check "nondefault-visibility-keeps-index" (!(bind (reqs) 8 (symbol.set! 13 2) == bind (reqs) 58 (symbol.set! 13 2)))
  check "own-verdef-keeps-index" (!(bind (reqs) 8 symbol false == bind (reqs) 58 symbol false))
  check "later-auxiliary-wins" (request (reqs 8 5941282 "VER_2") [] 8 ==
    some ⟨b "lib.so",(b "VER_2",b "VER_2"),5941282,false⟩)
