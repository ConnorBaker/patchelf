import VersionQualification
open Patchelf.Elf ClassView MappedVersym SourceRole
namespace Patchelf.Research.OrderedQuery

/-- Identify the actual acquisition bound and ordered route in this original file's role. -/
theorem gnu_role {v : View} (q : Qualified v bs ls origin)
    (hd : v.mappedDynamic bs ls origin = .ok (dyn,rows))
    (p : present rows 0x6ffffef5 = true) (ga : select rows 0x6ffffef5 = .ok addr)
    (seen : gnuLookup v.format (v.runtimeBytes (some ls) bs) addr (bs.size/v.format.symbol.size)
      = .ok (count,route)) : (count,route) = (q.bound,q.lookup) := by
  obtain ⟨_,_,_,read,hash⟩ := q.sourceHash
  cases Except.ok.inj (read.symm.trans hd)
  cases hash with
  | both _ _ _ _ address h | gnu _ _ address h =>
    cases Except.ok.inj (address.symm.trans ga)
    exact Except.ok.inj (seen.symm.trans h)
  | sysv _ absent _ _ _ => simp [p] at absent

theorem sysv_role {v : View} (q : Qualified v bs ls origin)
    (hd : v.mappedDynamic bs ls origin = .ok (dyn,rows))
    (noGNU : present rows 0x6ffffef5 = false) (sa : select rows 4 = .ok addr)
    (headerRead : v.runtimeBytes (some ls) bs addr 8 = .ok header)
    (seen : sysvLookup v.format (v.runtimeBytes (some ls) bs) addr
      (v.format.read header 0 4) (bs.size/v.format.symbol.size) = .ok (count,route)) :
    (count,route) = (q.bound,q.lookup) := by
  obtain ⟨_,_,_,read,hash⟩ := q.sourceHash
  cases Except.ok.inj (read.symm.trans hd)
  cases hash with
  | both _ yes _ _ _ _ | gnu _ yes _ _ => simp [noGNU] at yes
  | sysv _ _ address hdr h =>
    cases Except.ok.inj (address.symm.trans sa)
    cases Except.ok.inj (hdr.symm.trans headerRead)
    exact Except.ok.inj (seen.symm.trans h)

theorem field_of_route {v : View} (q : Qualified v bs ls origin)
    (same : (count,route) = (q.bound,q.lookup)) (inside : k < count) :
    observeRole v bs ls origin = .ok (route,some q.table) ∧
      2*k+1 < q.table.indices.size ∧ k < q.table.names.size := by
  rcases Prod.mk.inj same with ⟨rfl,rfl⟩
  exact ⟨q.actual,q.reached _ inside⟩

end Patchelf.Research.OrderedQuery
