import RuntimeEntryMeaning
import Std.WP
namespace ElfDenotation.DirectSpecification
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles SharedDocument NameOnly.RuntimeCore
open Std.WP Lean.Order
set_option experimental.vcgen true
private theorem observeResult (x : Except String α) :
    Triple x True (fun a => x = .ok a) (fun e => x = .error e) := by
  constructor
  cases x <;> intro _ <;> rfl


theorem wp_reads
    (headerRead : runtimeHeader file = .ok (order,elfHeader))
    (programsRead : readPrograms file order elfHeader = .ok programs)
    (payloadRead : SharedDynamicFormat.decode dynamicOwners file order programs = .ok payload) :
    runtimeEntries file = .ok (payload.entries.map entryMeaning) := by
  apply Std.WP.Except.of_eq_wp rfl (fun r => r = .ok (payload.entries.map entryMeaning))
  have total : Triple (runtimeEntries file) True (fun a => Except.ok (ε := String) a = .ok (payload.entries.map entryMeaning))
      (fun e => Except.error e = .ok (payload.entries.map entryMeaning)) := by
    have hspec := observeResult (runtimeHeader file)
    have pspec (o : ByteOrder) (h : HeaderValues .elf64) := observeResult (readPrograms file o h)
    have dspec (o : ByteOrder) (ps : List Program) := observeResult (SharedDynamicFormat.decode dynamicOwners file o ps)
    vcgen [runtimeEntries, hspec, pspec, dspec]
    all_goals grind
  exact total.le_wp trivial

end ElfDenotation.DirectSpecification
