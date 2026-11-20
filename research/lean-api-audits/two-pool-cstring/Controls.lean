import CommonReaders
open Patchelf.Elf ClassView
namespace Patchelf.Research.CommonPoolLibraryReview
-- Actual reader, with first terminator just beyond the smaller pool.
#eval do
  let lookup := fun (bytes : ByteArray) n => (CommonPool.strings bytes 0 n).lookup 0
  let checks := #[
    lookup ⟨#[97,98,0]⟩ 2 == none,
    lookup ⟨#[97,98,0]⟩ 3 == some (ByteArray.mk #[97,98]),
    lookup ⟨#[97,98]⟩ 100 == none,
    ([97,98] : List UInt8).takeWhile (· != 0) == [97,98],
    ([97,98,0] : List UInt8).takeWhile (· != 0) == [97,98],
    lookup ⟨#[0]⟩ 1 == some (ByteArray.mk #[]),
    lookup ⟨#[0]⟩ 0 == none]
  unless checks.all id do throw (IO.userError "CString bound/termination control failed")
  IO.println "PASS seven actual reader/prefix controls"
#print axioms CommonPool.lookup_iff
#print axioms CommonPool.names_extend
#print axioms CommonPool.refs_extend
#check ByteArray.extract_eq_extract_append_extract
#check ByteArray.extract_extract
#check ByteArray.size_extract
#check ByteArray.extract_eq_empty_iff
#check List.takeWhile_append
#check List.takeWhile_append_of_pos
end Patchelf.Research.CommonPoolLibraryReview
