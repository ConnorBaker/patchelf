import Apps
import ReferenceCover
open Patchelf.Elf Patchelf.Elf.ClassView
namespace Patchelf.Research.Apps

def hasHash (r : Reading) (key : ByteArray) : Bool :=
  r.any fun (_,xs) => xs.any fun bytes => NixReference.query bytes key

/-- Shared acquisition inversion, generalized from the earlier exact-value proof. -/
theorem member_infix (read : observe file qs=.ok r) (world : (page,values)∈r)
    (member : bytes∈values) : bytes.data.toList <:+: file.data.toList := by
  unfold observe at read
  cases elected : origins file qs with
  | error err => rw [elected] at read; contradiction
  | ok spans =>
    rw [elected] at read
    have same : sampled file spans=r := Except.ok.inj read
    rw [←same] at world
    obtain ⟨⟨_,windows⟩,_,equal⟩ := List.mem_map.mp world
    simp only [Prod.mk.injEq] at equal
    rcases equal with ⟨rfl,rfl⟩
    obtain ⟨span,_,rfl⟩ := List.mem_map.mp member
    exact LiveNameInfix.extract_infix file span.pos (span.pos+span.len)

theorem observed_hash (width : key.size=32) (read : observe file qs=.ok r)
    (hit : hasHash r key=true) : NixReference.query file key=true := by
  obtain ⟨⟨page,values⟩,world,hit⟩ := List.any_eq_true.mp hit
  obtain ⟨bytes,member,present⟩ := List.any_eq_true.mp hit
  exact (NixReference.query_iff_infix width).mpr
    (((NixReference.query_iff_infix width).mp present).trans (member_infix read world member))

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
