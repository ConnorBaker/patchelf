import OriginalPublish
import LiteralPublication
open Patchelf Patchelf.Elf ClassView StoredNeeded Patchelf.CLI
namespace Patchelf.Elf.ResolutionCache.Phases
open MappedPathSet OriginalComparison.ForceCLI Patchelf.Research.FreshPath

theorem FullOutput.literal (q : FullOutput src text.toUTF8 pe dest #[file])
    (s : PathNameSource) (live : q.b.rt=some rt) (seen : pathNameSource src=.ok (some s))
    (ready : OccurrenceReady s text.toUTF8) (has : hasRequestRole s text.toUTF8=true)
    (arch : src[4]?=some 2 ∧ src[5]?=some 1 ∧ src[18]?=some 183)
    (os : (OS.qualify q).isSome=true) (lit : Literal text dest file)
    (f : CheckedFit (emit src q.b.x.val) (emit (emit src q.b.x.val) q.a.f.plan.words) text.toUTF8)
    (p : PreEdit src (emit src q.b.x.val) s f.val q.b.n) :
    Publishes text dest file src (emit (emit src q.b.x.val) q.a.f.plan.words) := by
  obtain ⟨raw,path,name,named,h,short,ver,replace,sw,op⟩ := lit
  exact OriginalComparison.ForceCLI.literal text dest file _ _ raw path name named h short ver replace sw op
    (q.publish s f.val q.parseOriginal live seen ready has arch os f rfl p)

end Patchelf.Elf.ResolutionCache.Phases
#print axioms Patchelf.Elf.ResolutionCache.Phases.FullOutput.literal
