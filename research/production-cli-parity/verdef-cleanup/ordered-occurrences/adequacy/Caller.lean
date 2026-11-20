import Equivalence
import Patchelf.CLI
namespace VerdefAdequacy
open Patchelf Patchelf.CLI Patchelf.Elf ClassView

/-- Re-index source evidence for the same observed result. -/
private def fromOriginal (h : {s : VersionDefinitions // originalRead input = .ok s}) :
    SourceDefinitions input := ⟨h.val,(read_success input h.val).mpr h.property⟩

def originalDispatch (input : ByteArray) (e : ElfFile)
    (realize : Option (SourceDefinitions input) → Except CliError RunResult) : Except CliError RunResult := do
  if e.sections.any (·.type == Layout.ShType.SHT_GNU_VERDEF) then
    match h : originalRead input with
    | .error _ => pure ()
    | .ok source =>
      if let .ok (.bytes out) := realize (some (fromOriginal ⟨source,h⟩)) then
        if let .ok target := originalRead out then
          if source.retained target then return .bytes out
  realize none

theorem dispatch_agree (input : ByteArray) (e : ElfFile)
    (realize : Option (SourceDefinitions input) → Except CliError RunResult) :
    withVersionPath input e realize = originalDispatch input e realize := by
  unfold withVersionPath originalDispatch
  split <;> try rfl
  split
  · rename_i err he
    split
    · rfl
    · rename_i source hs
      have := (read_success input source).mpr hs
      simp_all
  · rename_i source hs
    have old := (read_success input source).mp hs
    symm
    split
    · simp_all
    · rename_i value hv
      have e := old.symm.trans hv
      cases e
      dsimp only [fromOriginal]
      split <;> simp_all
      rename_i out _ _
      have same := read_agree out
      cases a : originalRead out <;> cases b : readVersionDefinitions out <;>
        simp_all [Except.toOption]
end VerdefAdequacy
