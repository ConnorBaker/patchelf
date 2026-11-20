import Apps
import ReferenceCover
open Patchelf.Elf Patchelf.Elf.ClassView
namespace Patchelf.Research.Apps

def hasHash (r : Reading) (key : ByteArray) : Bool :=
  r.any fun (_,xs) => xs.any fun bytes => NixReference.query bytes key

theorem sampled_hash (os : Origins) (width : key.size=32) (hit : hasHash (sampled file os) key=true) :
    NixReference.query file key=true := by
  obtain ⟨pair,member,found⟩ := List.any_eq_true.mp hit
  obtain ⟨⟨page,spans⟩,_,same⟩ := List.mem_map.mp member
  cases same
  obtain ⟨bytes,inside,present⟩ := List.any_eq_true.mp found
  obtain ⟨span,_,same⟩ := List.mem_map.mp inside
  cases same
  apply (NixReference.query_iff_infix width).mpr
  exact ((NixReference.query_iff_infix width).mp present).trans (LiveNameInfix.extract_infix _ _ _)

theorem observed_hash (width : key.size=32) (read : observe file qs=.ok r)
    (hit : hasHash r key=true) : NixReference.query file key=true := by
  unfold observe at read
  cases elected : origins file qs with
  | error err =>
    rw [elected] at read
    contradiction
  | ok spans =>
    rw [elected] at read
    have same : sampled file spans=r := Except.ok.inj read
    exact sampled_hash spans width (same ▸ hit)

/-- Each file elects its own page worlds and physical origins. -/
theorem retained_hash (width : key.size=32) (before : observe src qs=.ok r)
    (present : hasHash r key=true) (retained : observe dst qs=observe src qs) :
    NixReference.query dst key=true :=
  observed_hash width (retained.trans before) present

theorem no_absent (width : key.size=32) (before : observe src qs=.ok r)
    (present : hasHash r key=true) (retained : observe dst qs=observe src qs) :
    NixReference.query dst key≠false := by
  rw [retained_hash width before present retained]
  decide
end Patchelf.Research.Apps
#print axioms Patchelf.Research.Apps.no_absent
