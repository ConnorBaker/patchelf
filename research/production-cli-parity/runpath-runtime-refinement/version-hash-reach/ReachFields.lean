import GNUQualification
import VersionQualification
import SysVReach
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.MappedVersym SourceRole
namespace Patchelf.Research.HashReach

/-- The same original-file dynamic and hash owners determine the bound in both certificates. -/
theorem gnu_field {v : View} (q : Qualified v bs ls origin)
    (hd : v.mappedDynamic bs ls origin = .ok (dyn,rows)) (hz : select rows 11 = .ok stride)
    (presentGNU : present rows 0x6ffffef5 = true) (ga : select rows 0x6ffffef5 = .ok addr)
    (counted : gnuExportCount v.format (v.runtimeBytes (some ls) bs) addr (bs.size/stride) = .ok count)
    (inside : k < count) : 2*k+1 < q.table.indices.size ∧ k < q.table.names.size := by
  obtain ⟨d,rs,z,dem,base,read,sz,hash⟩ := q.sourceHash
  cases Except.ok.inj (read.symm.trans hd)
  cases Except.ok.inj (sz.symm.trans hz)
  cases hash with
  | both _ _ _ _ address h | gnu _ _ address h =>
    cases Except.ok.inj (address.symm.trans ga)
    exact q.reached _ ((Except.ok.inj (counted.symm.trans h)) ▸ inside)
  | sysv _ absent _ _ _ => simp [presentGNU] at absent

theorem sysv_field {v : View} (q : Qualified v bs ls origin)
    (hd : v.mappedDynamic bs ls origin = .ok (dyn,rows)) (hz : select rows 11 = .ok stride)
    (noGNU : present rows 0x6ffffef5 = false) (sa : select rows 4 = .ok addr)
    (headerRead : v.runtimeBytes (some ls) bs addr 8 = .ok header)
    (counted : sysvExportCount v.format (v.runtimeBytes (some ls) bs) addr
      (v.format.read header 0 4) (bs.size/stride) = .ok count) (inside : k < count) :
    2*k+1 < q.table.indices.size ∧ k < q.table.names.size := by
  obtain ⟨d,rs,z,dem,base,read,sz,hash⟩ := q.sourceHash
  cases Except.ok.inj (read.symm.trans hd)
  cases Except.ok.inj (sz.symm.trans hz)
  cases hash with
  | both _ yes _ _ _ _ | gnu _ yes _ _ => simp [noGNU] at yes
  | sysv _ _ address hdr h =>
    cases Except.ok.inj (address.symm.trans sa)
    cases Except.ok.inj (hdr.symm.trans headerRead)
    exact q.reached _ ((Except.ok.inj (counted.symm.trans h)) ▸ inside)


theorem sysv_source_field {v : View} (q : Qualified v bs ls origin)
    (hd : v.mappedDynamic bs ls origin = .ok (dyn,rows)) (hz : select rows 11 = .ok stride)
    (noGNU : present rows 0x6ffffef5 = false) (sa : select rows 4 = .ok addr)
    (headerRead : v.runtimeBytes (some ls) bs addr 8 = .ok header)
    (rh : v.runtimeBytes (some ls) bs (addr+8) (4*(v.format.read header 0 4)) = .ok heads)
    (g : SysV.Graph v.format (v.runtimeBytes (some ls) bs)
      (addr+8+4*(v.format.read header 0 4)) (bs.size/stride))
    (roots : ∀ j < v.format.read header 0 4, let s := v.format.read heads (4*j) 4
      s ≠ 0 → g.path s ≠ [])
    (j : Nat) (hj : j < v.format.read header 0 4)
    (reach : SysV.Reach v.format (v.runtimeBytes (some ls) bs)
      (addr+8+4*(v.format.read header 0 4)) (v.format.read heads (4*j) 4) k) :
    2*k+1 < q.table.indices.size ∧ k < q.table.names.size := by
  obtain ⟨_,run,cover⟩ := SysV.sysvExportCount_reachable rh g roots
  exact sysv_field q hd hz noGNU sa headerRead run (cover j hj k reach)

end Patchelf.Research.HashReach
