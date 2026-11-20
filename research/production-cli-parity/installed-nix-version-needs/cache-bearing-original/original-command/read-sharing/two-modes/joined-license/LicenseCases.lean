import CacheModePlan
open Patchelf.Elf ClassView StoredNeeded
private def cell (n : UInt8) : Words := [(⟨0,1⟩,⟨#[n]⟩)]
private def input : ByteArray := ⟨#[0]⟩
example : Licensed input (cell 0) ((cell 1).map Prod.fst) ∧ Licensed input (cell 1) [] ∧
    ¬ Licensed input (cell 1 ++ cell 0) [] := by decide
example : Licensed input (cell 1 ++ cell 1) [] := by decide
