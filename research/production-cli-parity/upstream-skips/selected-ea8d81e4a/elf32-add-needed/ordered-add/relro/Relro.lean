import Patchelf.Elf.ClassPlacement
open Patchelf Elf ClassView
namespace OrderedAddPermissions

private theorem aligned (xs : List LoadPages) (w : Span)
    (pages : ∀ l ∈ xs, l.fileBase%4096=0 ∧ l.fileVA.pos%4096=0)
    (read : pageOrigin xs w=some off) : off%4096=w.pos%4096 := by
  let inv (p : Option Nat) := ∀ k, p=some k → k%4096=w.pos%4096
  suffices h : inv (pageOrigin xs w) from h _ read
  unfold pageOrigin
  apply List.foldlRecOn (motive := inv)
  · intro k h; contradiction
  · intro prior ih l mem k hk
    have bases := pages l mem
    simp only [Id.run,bind,pure, Bool.and_eq_true, decide_eq_true_eq] at hk
    split at hk
    · contradiction
    · split at hk
      · exact ih k hk
      · split at hk
        · contradiction
        · split at hk
          · simp only [Option.some.injEq] at hk
            omega
          · exact ih k (Option.filter_eq_some_iff.mp hk).1

theorem origin_mod (v : View) (src : ByteArray) (ls : List LoadPages)
    (layers : v.i386Pages src=some ls) (rd : v.runtimeOrigin (some ls) src va n=.ok s) :
    s.pos%4096=va%4096 := by
  cases h : pageOrigin ls ⟨va,n⟩ with
  | none => simp [View.runtimeOrigin,h,bind,Except.bind] at rd
  | some off =>
    by_cases fit : off+n≤src.size <;>
      simp [View.runtimeOrigin,h,fit,need,bind,Except.bind,pure,Except.pure] at rd
    subst s
    apply aligned _ _ _ h
    unfold View.i386Pages at layers
    by_cases ok : v.linuxI386 src <;> simp [ok,guard,bind,Option.bind,pure] at layers
    subst ls
    intro l mem
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
    simp [loadPages]

theorem sparse_interval (v : View) (src : ByteArray) (ls : List LoadPages)
    (layers : v.i386Pages src=some ls) (rd : v.runtimeOrigin (some ls) src va n=.ok s)
    (room : stride≤s.pos%4096) (len : Nat) :
    ((va-stride)/4096,(va-stride+(len+stride))/4096) = (va/4096,(va+len)/4096) := by
  have low := origin_mod v src ls layers rd
  congr 1 <;> omega
/-- The original selected pool lies at roVA + fileOffset in the offset-zero LOAD. -/
theorem ro_interval (v : View) (src : ByteArray) (ls : List LoadPages)
    (layers : v.i386Pages src=some ls) (read : v.runtimeOrigin (some ls) src (roVA+s.pos) n=.ok s)
    (grow : oldSize≤used) (fit : used≤(oldSize+4095)/4096*4096) :
    (roVA+used+4095)/4096 = (roVA+oldSize+4095)/4096 := by
  have low := origin_mod v src ls layers read
  omega

/-- Sparse DYNAMIC also moves the RW LOAD: subtracting the stride keeps the
    rounded start, and enlarging its memory extent keeps the exact end. -/
theorem sparse_load (v : View) (src : ByteArray) (ls : List LoadPages)
    (layers : v.i386Pages src=some ls) (rd : v.runtimeOrigin (some ls) src va n=.ok s)
    (room : stride≤s.pos%4096) (len : Nat) :
    ((va-stride)/4096,(va-stride+(len+stride)+4095)/4096) =
      (va/4096,(va+len+4095)/4096) := by
  have low := origin_mod v src ls layers rd
  congr 1 <;> omega
end OrderedAddPermissions
#print axioms OrderedAddPermissions.sparse_interval
#print axioms OrderedAddPermissions.ro_interval
#print axioms OrderedAddPermissions.sparse_load
