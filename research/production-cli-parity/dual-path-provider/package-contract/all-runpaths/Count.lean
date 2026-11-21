import SourceAction
namespace PackageRpath.Action
open Patchelf.Elf ClassView StoredNeeded StoredRunpath RetagPackage

theorem writtenWords (h : Header) (rs : List Row) :
    (tagWords h rs).length = (rs.filter (fun r => r.1 == 29)).length := by
  have aux (xs : List Row) (start : Nat) :
      (xs.zipIdx start |>.filterMap (fun (r,i) => if r.1=29 then
        let s := h.field i .tag
        some (s,encode h.v.format s.len 15)
        else none)).length = (xs.filter (fun r => r.1==29)).length := by
    induction xs generalizing start with
    | nil => rfl
    | cons a xs ih => by_cases k : a.1=29 <;> simp [List.zipIdx_cons,k,ih]
  exact aux rs 0
end PackageRpath.Action
