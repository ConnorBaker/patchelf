# One shared success obligation in the foreign dependency fitter

On Lean 4.37.0-rc1, enabling `Std.WP.vcgen +jp` reduces the success obligations for the fitting branch of `NeededReplacement.foreignWith` from two to one. The first-error obligation remains. The same SDK compiled the proof module to 153,472 bytes with ordinary vcgen and 150,248 bytes with join-point sharing, a reduction of 3,224 bytes (2.10%). Both RC1 proof variants import the identical extracted fitter. The difference is confined to proof elaboration.

| SDK and tactic | Success VCs | Other VCs | Proof module |
|---|---:|---|---:|
| 4.36.0-rc2, vcgen | 2 | 1 for the original reason | 169,360 bytes |
| 4.37.0-rc1, vcgen | 2 | 1 for the original reason | 153,472 bytes |
| 4.37.0-rc1, vcgen +jp | 1 | 1 for the original reason | 150,248 bytes |
| 4.29.1, Std.Do.mvcgen on the same leaf contracts | 2 | unresolved polymorphic throw obligations | no accepted proof |
| 4.29.1, Std.Do.mvcgen -elimLets +jp | 1 | same unresolved throw obligations | no accepted proof |

The 4.29.1 experiment uses its earlier PostShape encoding and open local specifications. Its partial result already shows shared success. Both variants left monad, PostShape and WP instance metavariables on the throw branch; the experiment makes no claim that 4.29.1 cannot prove this. The exact first-result equality kernel-checked separately on all three releases.

## What was compiled

`extract.py` obtains four function bodies from product commit `b61dc956d23b8caf5b8bed53e8d147a956021fec` and extracts the fitter directly from the enclosing `foreignWith`. The driver preserves the bind/match terms and all actual branch operators. The ABI file abstracts the callees, narrows records to accessed fields and replaces the observation payload types with opaque-leaf-compatible types. The enclosing definition with the fitter independently factored out is definitionally equal to the original extracted definition (`sameForeign := rfl`). The result measures this actual branch's control flow over abstract leaves. Neither an ELF image nor the complete project was compiled against the new SDK.

The two successful routes use either the original source or the buffer returned by replaceSlot. Both then check the wanted observation, call finishWith and retain the operands. The third route throws the stored reason. In `Spec.lean`, success and error predicates are universally quantified. The leaf contracts cover all possible inputs; success of finishWith establishes P and a separate hypothesis gives P → Q. The successful branches formerly asked for Q twice at that same continuation. `Boundary.firstResult` independently establishes the exact first-error behavior for arbitrary leaf outcomes. In the enclosing foreignWith, failure of fitting invokes the fallback and maps a fallback failure back to the fitting reason; the factorization preserves that enclosing behavior.

The AST census on 4.37 finds a single named join inside foreignWith, two in the IO function publishPathOrNeeded, and none inside cacheRemovalPublication or cachePublication. The 4.36 census agrees. Raw counts refer to the elaborated opaque-leaf bodies, not the compiler IR optimizer. We measured VCs on the actual pure fitter. The presence of two IO joins alone does not measure proof cost for actual IO. The historical 82 MiB ShippingCommand.dispatch proof unfolds flagFile and simplifies a reached IO world-state equality; it does not invoke vcgen. Its reduction would need separate work on that original caller. [Shipping proof](../../production-cli-parity/runpath-runtime-refinement/shadow-provider/mapped-version-need/action/ordinary-path-set/mixed-publication/shipping/ShippingCommand.lean)

The new tactic recognizes a do-elaborator-named lambda join, registers a shared continuation spec and combines the reachable incoming paths. Its unfold-spec rule zeta-reduces the **left** side only to preserve joins on the RHS. This is an implementation change in the standard unfold-spec preparation; the experiment enables/disables `+jp` on one released build and does not separately ablate zeta. Comparing the two releases with the same default tactic cannot attribute a difference solely to that implementation change. Earlier HeaderAutomation tests covered a different caller. [JoinPoint implementation](https://github.com/leanprover/lean4/blob/0b77e12952ad39077d80d8bd6b66d601f225c321/src/Lean/Elab/Tactic/VCGen/JoinPoint.lean#L27) · [Unfold-spec change](https://github.com/leanprover/lean4/commit/73534f48d953921f1c4e2a773380ec9fe0e2f767)

## Replay

Run `python3 replay.py --repo RESEARCH_REPO --sdk29 SDK29_BIN --sdk36 SDK36_BIN --sdk37 SDK37_BIN` with the matching aarch64 SDKs. The script re-extracts the exact branch, compiles identical on/off proof-module names and checks the expected remaining goals, including the documented older failed route. It kernel-checks every claimed success. The release archive `lean-4.37.0-rc1-linux_aarch64.tar.zst` (662,212,722 bytes) matched the official SHA-256 `ab28c2c36d3f5e79b5ef389896f585ef04c6a726a626f7037aef67595c13d04a`; the executable reported release commit `0b77e12952ad39077d80d8bd6b66d601f225c321`. No compiler source build, native product link, whole Flag dispatcher benchmark, or project-portability claim is involved. [Official release](https://github.com/leanprover/lean4/releases/tag/v4.37.0-rc1)
