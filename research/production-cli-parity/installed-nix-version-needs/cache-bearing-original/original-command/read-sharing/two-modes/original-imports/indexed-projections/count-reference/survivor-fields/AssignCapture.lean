import SymbolMember
import SectionCapture
namespace Patchelf.Elf.ResolutionCache.Phases
open ClassView StoredNeeded
/-- Final bounded assignment producer, including all later symbol-row writes. -/
theorem assignments_capture (src : ByteArray) (e : ElfFile) (note : Nat) (g : Geometry)
    (final : Bounded src) (i : Nat)
    (inside : i < e.sections.size) (survives : i ≠ note)
    (table : g.sh+e.sections.size*64 ≤ src.size)
    (run : assignments src e note g = .ok final) :
    ∃ ok bytes, compactRow e src (src.extract (g.sh+i*64) (g.sh+(i+1)*64)) note
      (g.sh+(if i<note then i else i-1)*64) = .ok (ok,bytes) ∧ bytes.size = 64 ∧
      ((⟨g.sh+(if i<note then i else i-1)*64,64⟩ : Span),bytes) ∈ final.val := by
  have finish (initial : Bounded src)
      (done : (do
        let (middle,allowed) ← sectionRows (put src) e src note g.sh initial
        let result ← symbolRows (put src) (fun x => readByte src x.val) (get16 src) e note middle
        unless allowed do throw "cache sh_info transport conflicts with an independently declared payload"
        pure result) = .ok final) :
      ∃ ok bytes, compactRow e src (src.extract (g.sh+i*64) (g.sh+(i+1)*64)) note
        (g.sh+(if i<note then i else i-1)*64) = .ok (ok,bytes) ∧ bytes.size = 64 ∧
        ((⟨g.sh+(if i<note then i else i-1)*64,64⟩ : Span),bytes) ∈ final.val := by
    generalize hs : sectionRows (put src) e src note g.sh initial = pair at done
    cases pair with
    | error err => simp [bind,Except.bind] at done
    | ok pair =>
      obtain ⟨middle,allowed⟩ := pair
      simp only [bind,Except.bind] at done
      obtain ⟨ok,bytes,row,size,mem⟩ := sectionRows_capture src e note g.sh i initial middle allowed
        inside survives table hs
      generalize hz : symbolRows (put src) (fun x => readByte src x.val) (get16 src) e note middle = z at done
      cases z with
      | error err => cases done
      | ok result =>
        cases allowed <;> dsimp [bind,Except.bind,pure,Except.pure] at done
        · cases done
        · cases done
          exact ⟨ok,bytes,row,size,symbolRows_member src e note middle final _ mem hz⟩
  let base := put src (put src (put src (empty src) g.off ⟨Array.replicate g.len 0⟩)
    56 (Writer.writeU16 g.phdrs.size.toUInt16)) 60 (Writer.writeU16 (e.sections.size-1).toUInt16)
  unfold assignments layout at run
  split at run
  · simp only [pure_bind] at run
    generalize hp : programRows (put src) g.ph g.phdrs
      (put src base 62 (Writer.writeU16 (e.header.shstrndx-1))) = p at run
    cases p with
    | error err => simp [bind,Except.bind] at run
    | ok initial => exact finish initial (by simpa only [bind,Except.bind] using run)
  · simp only [pure_bind] at run
    generalize hp : programRows (put src) g.ph g.phdrs base = p at run
    cases p with
    | error err => simp [bind,Except.bind] at run
    | ok initial => exact finish initial (by simpa only [bind,Except.bind] using run)
end Patchelf.Elf.ResolutionCache.Phases
#print axioms Patchelf.Elf.ResolutionCache.Phases.assignments_capture
