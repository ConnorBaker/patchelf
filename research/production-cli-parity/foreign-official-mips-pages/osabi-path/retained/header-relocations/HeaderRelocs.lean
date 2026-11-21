import HeaderView
import ModeRelocs
import LinkedSupport
open Patchelf Elf ClassView StoredNeeded DirectRelocations
namespace OsAbiCheck

private theorem rows_frame (v : View) (src : ByteArray) (ws : Words) (area : Span)
    (permit : Licensed src ws [area]) :
    v.format.rows (emit src ws) area = v.format.rows src area := by
  have fit := (permit.2 area (by simp)).1
  have fields (i : Nat) (hi : i < area.len/v.format.dynamic.size) :
      v.format.field (emit src ws) v.format.dynamic (area.pos+i*v.format.dynamic.size) =
      v.format.field src v.format.dynamic (area.pos+i*v.format.dynamic.size) := by
    apply ModeVirtual.fields src ws area permit fit
    · omega
    · have m := Nat.mul_le_mul_right v.format.dynamic.size (Nat.succ_le_of_lt hi)
      have n := Nat.div_mul_le_self area.len v.format.dynamic.size
      rw [Nat.succ_mul] at m
      omega
  unfold Format.rows
  simp only [emit_size,Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.size,Nat.sub_zero,Nat.div_one]
  congr 1
  simp only [pure_bind,Nat.add_sub_cancel]
  congr 1
  apply List.forIn'_congr rfl rfl
  intro i hi acc
  dsimp only
  rw [fields i (by simpa using hi)]

structure HeaderRelocations (src staged : ByteArray) where
  fmt : Format
  tables : Array (RelocationTable × Bool)
  old : relocationViews src View.i386ProgramRoles sample=.ok (fmt,[tables])
  next : relocationViews staged View.i386ProgramRoles sample=.ok (fmt,[tables])

theorem HeaderRelocations.finish (h : HeaderRelocations src staged) (out : ByteArray)
    (next : retainRuntimeRelocations staged out=.ok ()) : retainRuntimeRelocations src out=.ok () := by
  by_cases same : (staged == out)=true
  · have eq : staged = out := by
      cases staged with | mk a =>
        cases out with | mk b =>
          change (a == b)=true at same
          exact congrArg ByteArray.mk (eq_of_beq same)
    subst out; exact retain_eq_sample h.fmt h.tables h.old h.next
  unfold retainRuntimeRelocations at next ⊢
  by_cases identity : (src == out)=true
  · simp [identity,pure,Except.pure]
  simp only [if_neg same,pure_bind] at next
  simp only [if_neg identity,pure_bind]
  have eq := h.old.trans h.next.symm
  unfold sample at eq
  rwa [eq]

private instance : DecidableEq Span := fun a b =>
  decidable_of_iff (a.pos=b.pos ∧ a.len=b.len) (by cases a; cases b; simp [Span.mk.injEq])

/-- All relocation and backing resources are elected from the original bytes. -/
def headerRelocations (src : ByteArray) (code : UInt8) (v : View)
    (fit : 7<src.size) (seen : view src=.ok v)
    (fresh : view (src.set! 7 code)=view src) :
    Except String (HeaderRelocations src (src.set! 7 code)) := do
  let ws := words code
  let pht := Span.mk v.pht.pos (v.segments.size*v.format.program.size)
  let ext := v.dynamicExtents src v.pht.pos
  let some d := ext[0]? | throw "missing relocation DYNAMIC"
  let ⟨decl⟩ ← ModeVersions.needProof (ext=#[d] ∧ d.len≠0) "expected one active relocation DYNAMIC"
  let ⟨pg⟩ ← ModeVersions.needProof (Licensed src ws [pht]) "EI_OSABI intersects program headers"
  let ⟨machine⟩ ← ModeVersions.needProof (v.format.field src v.format.header 0 .machine=8) "expected MIPS"
  let ⟨area,origin⟩ ← ModeVersions.readOriginal (v.backing src d.pos (d.len/v.format.dynamic.size*v.format.dynamic.size))
  let ⟨old,read⟩ ← ModeVersions.readOriginal (v.format.rows src area)
  let ⟨dynamic⟩ ← ModeVersions.needProof (Licensed src ws [area]) "EI_OSABI intersects runtime DYNAMIC"
  let ⟨records⟩ ← ModeVersions.needProof (Licensed src ws (supports v src old)) "EI_OSABI intersects runtime relocation records"
  let ⟨tables,sampleRead⟩ ← ModeVersions.readOriginal (v.observeRelocationRows src none old sample)
  have prof (bs : ByteArray) (m : v.format.field bs v.format.header 0 .machine=8) : v.i386Pages bs=none := by
    unfold View.i386Pages View.linuxI386
    simp only [m,show ((8 : Nat)==3)=false from rfl,Bool.and_false,Bool.false_and]
    rfl
  have prog (i : Nat) (hi : i<v.segments.size) :=
    ModeVirtual.table_fields v.format v.format.program v.pht.pos _ _ pg (pg.2 pht (by simp)).1 rfl i hi
  have back : ∀ a n, v.backing (emit src ws) a n=v.backing src a n := Patchelf.Research.SonameAllocation.planned_backing v _ _ _ emit_size prog
  have srcActive : v.activeRuntimeRows src d.pos d.len none=.ok old := by
    unfold View.activeRuntimeRows
    simp only [View.runtimeOrigin,origin,pure_bind,read]
    rfl
  have outActive : v.activeRuntimeRows (emit src ws) d.pos d.len none=.ok old := by
    unfold View.activeRuntimeRows
    simp only [View.runtimeOrigin,back,origin,pure_bind,rows_frame v src ws area dynamic,read]
    rfl
  have eq := observe_eq v src (emit src ws) old old sample (fun _ _ => rfl) (framed_bytes v src ws old records back)
  have a := direct v src d old seen (prof src machine) decl.1 decl.2 srcActive sampleRead
  have ef : emit src ws = src.set! 7 code := emit_header src code fit
  have mach := (field_header v.format src code fit .machine (by intro h; cases h)).trans machine
  have extents := (ModeVirtual.extents_same src ws v _ pg (pg.2 pht (by simp)).1).trans decl.1
  have b := direct v (emit src ws) d old (ef ▸ fresh.trans seen) (ef ▸ prof _ mach) extents decl.2 outActive (eq.symm.trans sampleRead)
  return ⟨v.format,tables,a,ef ▸ b⟩

end OsAbiCheck
#print axioms OsAbiCheck.headerRelocations
#print axioms OsAbiCheck.HeaderRelocations.finish
