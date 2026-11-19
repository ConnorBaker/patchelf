import GapInsertion
import Std.Data.Iterators.Lemmas.Combinators.TakeWhile
import Std.Data.Iterators.Lemmas.Producers.Range
import Init.Data.Range.Polymorphic.NatLemmas
namespace ElfDenotation.GapInsertion
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore SharedFormat SharedDocument
open NameOnly.RuntimeCore ScheduleAudit ScheduleMaterialization SharedDefinitionProbe Std Std.Iterators
def prefixSlackIter (source : Buffer) (image : Image) (rw relro : Program) (wi li size : Nat) : Nat :=
  let limit := min size (min rw.fileSize.val (min rw.memorySize.val
    (min relro.fileSize.val relro.memorySize.val)))
  ((0...limit).iter.takeWhile fun i =>
    let off := rw.offset.val+i
    let va := rw.address.val+i
    freeGap source image off 1 &&
    image.sections.rows.all (fun row => !(SectionVersions.field row .flags &&& 2 != 0) ||
      apart va 1 (SectionVersions.field row .address) (SectionVersions.field row .fileSize)) &&
    image.programs.zipIdx.all (fun (p,index) => index == wi || index == li ||
      (apart off 1 p.offset.val p.fileSize.val && apart va 1 p.address.val p.memorySize.val))).length

@[csimp] theorem prefixSlack_eq_iter : @prefixSlack = @prefixSlackIter := by
  funext source image rw relro wi li size
  unfold prefixSlack prefixSlackIter
  rw [← Iter.length_toList_eq_length, Iter.toList_takeWhile_of_finite]
  simp only [Std.Rco.toList_iter, List.range_eq_toList_rco]
  rfl

def prefixSlackList (source : Buffer) (image : Image) (rw relro : Program) (wi li size : Nat) : Nat :=
  let limit := min size (min rw.fileSize.val (min rw.memorySize.val
    (min relro.fileSize.val relro.memorySize.val)))
  ((List.range limit).takeWhile fun i =>
    let off := rw.offset.val+i
    let va := rw.address.val+i
    freeGap source image off 1 &&
    image.sections.rows.all (fun row => !(SectionVersions.field row .flags &&& 2 != 0) ||
      apart va 1 (SectionVersions.field row .address) (SectionVersions.field row .fileSize)) &&
    image.programs.zipIdx.all (fun (p,index) => index == wi || index == li ||
      (apart off 1 p.offset.val p.fileSize.val && apart va 1 p.address.val p.memorySize.val))).length

end ElfDenotation.GapInsertion
