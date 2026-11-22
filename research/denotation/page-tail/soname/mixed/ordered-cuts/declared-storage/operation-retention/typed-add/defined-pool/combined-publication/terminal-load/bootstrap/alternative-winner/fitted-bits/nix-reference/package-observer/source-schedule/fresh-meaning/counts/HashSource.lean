import HashReplay
namespace Patchelf.Elf.ClassView.RuntimePathStop
open StoredNeeded StoredMeaning MappedVersym

/-- A successful read returns original bytes. Its license proves that the
    same page-selected bytes will be present after the planned assignments. -/
def hashRead (v : View) (src : ByteArray) (ws : Words) (layers : List LoadPages) : ReadHash := fun a n => do
  let s ← v.runtimeOrigin (some layers) src a n
  if Licensed src ws [s] then return s.bytes src
  throw "planned write changes a runtime hash input"

theorem hashRead_sound (v : View) (src : ByteArray) (ws : Words) (layers : List LoadPages) :
    (∀ a n, Refines (hashRead v src ws layers a n) (v.runtimeBytes (some layers) src a n)) ∧
    (∀ a n, Refines (hashRead v src ws layers a n) (v.runtimeBytes (some layers) (emit src ws) a n)) := by
  have same {a n val} (h : hashRead v src ws layers a n = .ok val) :
      v.runtimeBytes (some layers) src a n = .ok val ∧
      v.runtimeBytes (some layers) (emit src ws) a n = .ok val := by
    cases orig : v.runtimeOrigin (some layers) src a n with
    | error e => simp [hashRead,orig,bind,Except.bind] at h
    | ok s =>
      by_cases lic : Licensed src ws [s]
      · simp only [hashRead,orig,bind,Except.bind,if_pos lic,pure,Except.pure,Except.ok.injEq] at h
        subst val
        exact ⟨mappedBytes orig,(mappedBytes ((StoredMeaning.origin_same v src ws ..).trans orig)).trans
          (congrArg Except.ok (emit_read lic (by simp)))⟩
      · simp [hashRead,orig,lic,bind,Except.bind,pure,Except.pure] at h
  exact ⟨fun _ _ _ h => (same h).1,fun _ _ _ h => (same h).2⟩

def stableGNU (v : View) (src : ByteArray) (ws : Words) (layers : List LoadPages)
    (addr limit width : Nat) : Except String (PLift
      (gnuLookup v.format (v.runtimeBytes (some layers) (emit src ws)) addr limit width =
       gnuLookup v.format (v.runtimeBytes (some layers) src) addr limit width)) := do
  let r := hashRead v src ws layers
  let ⟨value,got⟩ ← marked (gnuLookup v.format r addr limit width)
  let both := hashRead_sound v src ws layers
  return ⟨(gnu_refines v.format r _ both.2 addr limit width value got).trans
    (gnu_refines v.format r _ both.1 addr limit width value got).symm⟩

def stableSysV (v : View) (src : ByteArray) (ws : Words) (layers : List LoadPages)
    (addr limit : Nat) : Except String (PLift (∃ h,
      v.runtimeBytes (some layers) (emit src ws) addr 8 = .ok h ∧
      v.runtimeBytes (some layers) src addr 8 = .ok h ∧
      sysvExportCount v.format (v.runtimeBytes (some layers) (emit src ws)) addr (v.format.read h 0 4) limit =
        sysvExportCount v.format (v.runtimeBytes (some layers) src) addr (v.format.read h 0 4) limit)) := do
  let r := hashRead v src ws layers
  let ⟨h,head⟩ ← marked (r addr 8)
  let ⟨value,got⟩ ← marked (sysvLookup v.format r addr (v.format.read h 0 4) limit)
  let both := hashRead_sound v src ws layers
  let new := sysv_refines v.format r _ both.2 addr _ limit value got
  let old := sysv_refines v.format r _ both.1 addr _ limit value got
  return ⟨⟨h,both.2 addr 8 h head,both.1 addr 8 h head,by
    simp only [sysvExportCount,new,old]⟩⟩
end Patchelf.Elf.ClassView.RuntimePathStop
#print axioms Patchelf.Elf.ClassView.RuntimePathStop.stableGNU
#print axioms Patchelf.Elf.ClassView.RuntimePathStop.stableSysV
