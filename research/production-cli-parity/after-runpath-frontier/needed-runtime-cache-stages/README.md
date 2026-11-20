# Versioned NEEDED substitution after cache removal

On production `3836c527`, an invalidating request elects the resolution cache from the original bytes. The new staged witness admits a canonical or renamed section when the runtime note has a separate owner. Its result certifies the ordinary `main --replace-needed … --output … input.elf` destination action on reached operand and file reads. Starting from each file's own bytes, the ordered owner observations undergo the requested one-step substitution and the ordered auxiliary version requirements agree. [Production selector](../../../../lean/Patchelf/Elf/ResolutionCache.lean) · [staged theorem](CheckedCache.lean) · [executable witness](CachedWitness.lean)

The two source stages have different evidentiary roles. On the original, file/trailer resources, the numeric owner and the request's invalidation bit permit the real cache remover to return an intermediate. Its bytes are the source for a fresh parse, assignment and typed-validation resource check. Admission also compares the original and intermediate owner names and auxiliary requirements. The theorem derives parsing, validation and fresh interpretation of the final substituted bytes. Deriving the intermediate resources and this equality solely from the original file's geometry remains open. The reached-I/O equation identifies the action on the destination. Successful publication and native provider lookup were observed separately on the finite fixtures. [First-stage theorem](CacheRoom.lean) · [original-only sibling](../needed-runtime-cache-role/README.md)

The earlier staged proof checked the intermediate for an absent cache section and empty program-relative history. The ordinary command elects its request before the single removal and carries that decision to the substitution. The transported proof consumes the shared `replacement_step` at that continuation and eliminates both checks. The historical source used the section name to elect the removal. This successor consumes the actual runtime-aware `removalIndex`. The conservative section-index and symbol-table bounds on `CacheRoom` still apply. [Historical package](../production-needed-cached/README.md) · [shared replacement step](../needed-runtime-cache-role/NeededActions.lean)

## Controls and cost

Both versioned AArch64 fixtures select section 24 and return six observed owner entries and three version-requirement groups. The canonical input and its section-name-only mutation each run with the old provider before and after cache removal, then run with the renamed provider after replacement. Their checked output equals production byte for byte. On both unversioned counterparts the command retains the note and the staged qualifier declines the noninvalidating request. Making a GNU EH frame program row overlap one cache byte causes both the qualifier and command to report the unsupported shared owner and preserve an existing destination. These controls observe the native providers in two explicit library directories. [Five cases, hashes and diagnostics](native.json) · [fixture builder and executions](controls.py)

The new verification reuses 16 exact parent artifacts and compiles five staged leaves, then checks all 813 owned declarations in their joint 21-module research closure. The five leaves use 347 physical and 315 nonblank lines. The full research closure uses 1,727 physical lines. Counting the 78 imported production modules gives 27,530 physical lines across 99 modules. The runner adds 13 physical lines separately. On the older production revision the staged union counted 27,424 physical lines. The increase includes the changed production selector and updated shared public proof. These totals measure Lean source including erased proofs. A first local control launcher omitted a dependency's auxiliary Lean data from its symlinked import directory. A separate attempt to give the probe a global `main` collided with production's `main`. The final five-case run uses the intact import tree and a probe with a top-level evaluation. [Source and import pins](source-pins.json) · [joined declaration audit](verification.json) · [complete source cost](source-cost.json)

## Reproduction

Use Lean 4.29.1 (f72c35), its matching Lake, an AArch64 native compiler and binutils. From this directory, set REPO to the checkout containing the research history and LEAN to the SDK binary. The shared verifier reads immutable historical sources from Git and builds a single research import directory from scratch.

~~~sh
set -eu
here=$(pwd)
work=$(mktemp -d)
rev=3836c5272efec35baaf87f0f09cd3fc767b8f34f
git -C "$REPO" worktree add --detach "$work/product" "$rev"
(cd "$work/product/lean" && lake build && lake build Patchelf.Elf.ByteRoundtrip)
python3 "$here/../production-needed-public/verify.py" --catalogue "$here/source-pins.json" \
  --revision "$rev" --repository "$REPO" --production "$work/product" --lean "$LEAN" --output "$work/proof"
python3 "$here/controls.py" --lean "$LEAN" --product "$work/product" --imports "$work/proof/imports" \
  --runner "$here/CacheRun.lean" --output "$work/native"
~~~
