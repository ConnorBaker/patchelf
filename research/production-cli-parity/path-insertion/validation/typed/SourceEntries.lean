import TypedPayload
import TypedDynamic
namespace Patchelf.Research.ProductionInsertion
open Elf

/-- The actual old typed DYNAMIC gives the pre-terminator bounds and the
terminal tag. Physical spare-row availability is a separate source resource. -/
theorem entries_from_source {e : ElfFile} {g : Growth e} {p : StringTable} {pre : Array DynEntry}
    {stop : DynEntry} (r : Roles e g p (pre.push stop)) (valid : e.IsValid)
    (s : String) (addr : UInt64) (force : Bool) (fit : p.bytes.size < 2^64) :
    PayloadRows.Entries (TypedDynamic.insert pre addr (UInt64.ofNat (p.append s).1.bytes.size)
      (if force then .rpath else .runpath) (UInt64.ofNat p.bytes.size) stop) (p.append s).1 := by
  have sourcePool : e.dynstr = some p := by
    unfold ElfFile.dynstr
    rw [r.str]
    simp only [ElfFile.contentAt,Option.bind_some,dif_pos g.pool.isLt]
    rw [show e.sections[g.pool.val].content = _ from r.poolContent]
  have sourceRows : e.dynamic = some (pre.push stop) := by
    unfold ElfFile.dynamic
    rw [r.dyn]
    simp only [ElfFile.contentAt,Option.bind_some,dif_pos g.dynamic.isLt]
    rw [show e.sections[g.dynamic.val].content = _ from r.dynContent]
  obtain ⟨_,last,onlyLast⟩ := valid.dynamic_wf.1 _ sourceRows
  have ended : stop.tag = .null := by simpa using last
  have active (row) (inPre : row ∈ pre) : row.tag ≠ .null := by
    obtain ⟨i,hi,rfl⟩ := Array.mem_iff_getElem.mp inPre
    intro null
    have h : i < (pre.push stop).size := by simp; omega
    have eq := onlyLast i h (by simpa only [Array.getElem_push_lt hi] using null)
    simp only [Array.size_push,Nat.add_sub_cancel] at eq
    omega
  have bounds (row) (inPre : row ∈ pre) (str : row.isStringRef = true) : row.value.toNat < p.bytes.size := by
    obtain ⟨i,hi,rfl⟩ := Array.mem_iff_getElem.mp inPre
    have h : i < (pre.push stop).size := by simp; omega
    have v := valid.dynamic_wf.2 _ _ sourceRows sourcePool i h (by simpa only [Array.getElem_push_lt hi] using str)
    simpa only [Array.getElem_push_lt hi] using v
  have room := StringTable.append_size p s
  exact ⟨TypedDynamic.terminated active (by cases force <;> decide) ended,TypedDynamic.back_null ended,
    TypedDynamic.stringRefs bounds (by omega) (by rw [UInt64.toNat_ofNat_of_lt' fit]; omega) ended⟩

end Patchelf.Research.ProductionInsertion
