import Patchelf.CLI.Flags

open Patchelf.Elf Patchelf.CLI
namespace StagePool

local instance : LawfulBEq ByteArray := ClassView.byteArrayLawfulBEq

/-- The changed-ABI branch compares successful pool reads. Every original offset
    in the corresponding role therefore gives the same lookup (even an error). -/
theorem allLookups {src staged : ByteArray} {old fresh : List ByteArray}
    (a : i386Pools src = .ok old) (b : i386Pools staged = .ok fresh)
    (accepted : (do ClassView.need ((← i386Pools src) == (← i386Pools staged)) "OS ABI changes an i386 mapped string pool") = .ok ()) (role index : Nat) :
    old[role]?.bind (fun p => (StringTable.mk p).lookup index) =
      fresh[role]?.bind (fun p => (StringTable.mk p).lookup index) := by
  simp [a,b,ClassView.need,Bind.bind,Except.bind] at accepted
  split at accepted
  · rename_i eq
    rw [eq]
  · contradiction
end StagePool
