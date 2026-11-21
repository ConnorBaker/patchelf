# Successful provider and terminal observations with Std.Do

Both historical `ProviderSuccess.provider` and the new source-enrolled cache-winner theorem derive the actual ordered optional-name read at the returned bytes. Success of the earlier call is a premise here. These proofs describe successful runs. They do not replace the separately derived source conditions that ensure a run succeeds.

On ecbf the exact 70-line Success.lean at b8ec3bf0e was compiled directly. Its matched mvcgen version preserves the same theorem type and actual reader. On 0ba004036 the direct Shared.lean common read-back proof supplies both the pure provider and the later cache winner; its two public corollaries consume the corresponding branch proof. Both implementations share original enrollment, empty/invalid-name cases and the same `providerPathSpelling` traversal. No production code changed from these comparisons.

| Root | Project modules | Physical lines | Project imports |
|---|---:|---:|---:|
| Historical direct provider |63|21278|143|
| Historical WP provider |64|21308|144|
| Direct provider + cache winner |145|33573|338|
| WP provider + cache winner |146|33603|340|

On the old provider root, the new 48-line caller consumes 52 lines of shared WP/proof adapter, replacing 70. On the two-endpoint successor comparison direct is Guard78 + Shared53; WP is WPGuard56 + WPShared53 + WPFallback52. Both WP unions add 30 physical lines. The successful local callback abstraction in the direct version is `readBack`: it interprets original enrollment and re-elects the actual returned bytes once for either successful route. Providing both direct results adds 16 lines to the preceding terminal-only proof. Keeping independent copies of their common callback argument is unnecessary.

`WPFallback.lean` imports Std.Tactic.Do from the pinned SDK. Its triple has original precondition True and unconstrained exceptions. Each actual subread is specified by equality to its literal successful return, proved by cases on Except; no postcondition on a future file is assumed. MVCGen follows the actual pure provider retry with no path, whose inner version retry is disabled. The earlier serial+callback proof uses mvcgen too. The parent chooser has both the serial and fallback branch checked. We specialize verification conditions to `Except String` / `.except String .pure` where inference leaves monad variables. The tactic's SDK experimental warning is disabled explicitly. Without local opacity for the large original reader definitions direct expansion hit 200,000 and 900,000 heartbeats. Registering a single unrestricted witness as the only spec for the program fails to expose the subexpression bearing the callback fact. No product decision should be justified by the failed trial. The final strict comparisons and all four kernels passed at default heartbeat settings.

Four additional real flagFile invocations per version on the original linked AUDIT test exercised an identity rename, a missing original name, a changed result and counted embedded NUL. Both identities returned the exact source, the changed result passed the role oracle, and the refused command preserved its sentinel. The prior terminal packet carries the ten full command comparisons and the separate injected-cache discriminator. We retain the smaller direct proof for this proof-only use, with zero impact on runtime eligibility or reads.

`python3 replay.py REPO SDK_BIN EcbfLower ZeroBaLower` recompiles only the comparison leaves and checks their source/facet identities. The preceding terminal-cache packet binds the two lower sources and real test fixture. For the four mode controls, run `lean --run Modes.lean` with the matching lower on LEAN_PATH in a temporary directory containing that packet's original file. Compare with modes.log.
