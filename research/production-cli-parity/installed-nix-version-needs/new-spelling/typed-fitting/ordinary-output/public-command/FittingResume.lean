import SonameProjection
import PhysicalSlot
import FlagPathStep
import MovedParse
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.StoredNeeded Patchelf.CLI
open Patchelf.Research.FreshPath
namespace Patchelf.Research.FittingSlot

abbrev Resumed (opts : Options) (src text out : ByteArray) (pe target : ParsedElf) :=
  (flagReplacePathBytes opts text).run (initialPathState src pe) =
    pure ((),⟨⟨out,target,#[],none⟩,none,none⟩)

private theorem output_unique {a b : ByteArray} (h : (Except.ok (RunResult.bytes a) : Except CliError _) = .ok (.bytes b)) : a = b :=
  RunResult.bytes.inj (Except.ok.inj h)

def Accepted.proposed (a : Accepted src text e mode) : ElfFile :=
  putPool e a.pool ⟨rewritePathRange a.typed.dynstr.bytes a.start a.stop text⟩

def Accepted.resume (opts : Options) (pe : ParsedElf) (a : Accepted src text pe.elf opts.forceRpath)
    (parsed : parse src = .ok pe) (w : Wire a)
    (rel : retainRuntimeRelocations src (emit src a.words) = .ok ()) :
    Except String {target : ParsedElf // target.elf = a.proposed ∧ parse (emit src a.words) = .ok target ∧
      Resumed opts src text (emit src a.words) pe target} := do
  let ⟨target,model,hr⟩ ← VersionSupport.MovedParse.qualified a.proposed
  let ⟨reads⟩ ← Soname.demand ((pathProgramReads src pe.elf).isEmpty = true) "original pool has program reads"
  let ⟨single⟩ ← Soname.demand (¬(pe.elf.dynamic.getD #[]).countP (·.isRpathish) > 1) "multiple original path rows"
  have out : parse (emit src a.words) = .ok target := by
    have eq : emit src a.words = encodeBody a.proposed :=
      output_unique ((w.ordinary a (opts := opts)).symm.trans (a.before.replace (opts := opts)))
    exact (congrArg parse eq).trans hr
  have dispatch : flagPathResult opts (initialPathState src pe) text = .ok (.bytes (emit src a.words)) := by
    simp only [flagPathResult,initialPathState,ProgramEditSource.ofInput,if_neg single]
    exact w.ordinary a
  return ⟨target,model,out,flag_path_step opts text src _ pe target parsed out (Array.isEmpty_iff.mp reads) rel dispatch⟩

end Patchelf.Research.FittingSlot
#print axioms Patchelf.Research.FittingSlot.Accepted.resume
