import Actual
import RawDomain
import Admitted
open Patchelf.Elf.ClassView ObjectBlocks

/-- Every successful prior payload within the source word range has its identical full byte meaning. -/
theorem FastOrigin.migrate (old : Prior86.objectPayload v src ls s = .ok result)
    (width : s.pos+s.len ≤ 256^v.format.word) :
    ∃ p, objectPayload v src ls s = .ok p ∧
      result = FastOrigin.compact (fun i : Fin s.len => (value p i).getD 0) := by
  obtain ⟨q,ok,eq⟩ := FastOrigin.retained old width
  refine ⟨(s.len,q.val),?_,eq⟩
  rw [raw_blocks,ok]
  rfl

/-- A raw covering-LOAD query outside ELF64's address range distinguishes the admission rules. -/
theorem FastOrigin.widthNecessary :
    let v : View := ⟨⟨true,false⟩,3,0,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,#[],#[]⟩
    let layers := [loadPages 4096 fun
      | .address => 2^64
      | .memorySize => 8192
      | .flags => 4
      | _ => 0]
    let s : Span := ⟨2^64,8192⟩
    Prior86.objectPayload v .empty layers s = .ok (8192,none) ∧
      objectPayload v .empty layers s = .error "object extent exceeds address space" := ⟨rfl,rfl⟩
