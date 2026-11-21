# First successful private dependency lookup

Keep the existing finite resolver. Reimplementing its walk with the core first-hit operation preserves its meaning and saves three lines across the complete matched package theorem. Keeping the current walk and applying the core law through an adapter costs seven more lines than direct induction. The historical optional package query already uses the core law.

A continuing miss maps to `none`, a fatal probe to `some (.error fault)`, and a successful probe to `some (.ok raw)`. The first present value stops the scan. `Option.elim` then gives the existing missing, failed or chosen outcome. The all-input `walk_find` equation includes arbitrary faults and candidate order. Both proofs of the first-stop iff characterize the executed prefix. Each earlier candidate must continue. The tail may contain another hit, a fatal result or any other probe. [Core formulation](ViaFind.lean) · [Direct induction](ViaWalk.lean)

The reached-step theorem distinguishes reusing the first resident record with the expanded name from opening a new file. Reuse leaves the alias ledger unchanged and requires no preparation. An open may return a different canonical object than its raw descriptor. The theorem returns the exact ledger from the existing registration. The finite resolver's preparation and expansion errors retain their original order. Its existing reachability, installation transport and all 27 historical guards passed against both walk implementations. [Reached-step and resident iff laws](Reached.lean)

The package bridge calls the real per-ordinal `RetagPackage.Context.provider`. For an enrolled NEEDED occurrence with a slash-free expanded name it proves a resident-or-first-hit iff. For an executable private hit it establishes both the package result and the finite resolver's chosen identity and ledger from the reached probes, the catalogue answers through the private directory, and the actual registration result. It requires no agreement after that directory. The caller identifies which returned object is private at its installation root. The package API represents traversable misses. The finite resolver can also return a fatal error. A resolved slash-containing name uses the package's direct lookup after consulting residents, and an absent ordinal returns outer `none`. [Package bridge](PackageHit.lean)

| Package proof including actual runtime reader | Reachable project modules | Physical Lean lines |
| --- | ---: | ---: |
| Existing walk with direct first-stop induction | 24 | 4,787 |
| Existing walk with all-input conversion to the core first-hit law | 24 | 4,794 |
| Core first-hit implementation of walk and native core law | 24 | 4,784 |

Each total includes 17 product modules (4,295 lines), Selected and Runtime (156 lines), the full finite resolver including transport, and the actual reached and package theorems. The proposed resolver grows from 217 to 222 lines. Its first-stop proof shrinks enough to offset that increase. The control and fixture drivers are additional. We recompiled each complete finite resolver, both actual clients and checked each control root in the kernel. The separate historical `ActualPathMeaning` client consumes `run` and `run_transport`; its older ELF/Mathlib proof closure was outside this comparison. The historical `Package.privateHit_query` already uses `List.findSome?_eq_some_iff` and `findSome?_eq_none_iff` for its optional lookup. Those two core theorems are available in SDK 4.29.1 `Init/Data/List/Find.lean`. The matching Mathlib release at `5e932f97dd` uses `findSome?` in elaboration/tactic clients; these proofs import Init. [Bound sources and totals](results.json) · [Trial implementation diff](finite.patch)

On two byte-verified Nix Bash files, the actual mapped string reader enrolled `libc.so.6` at ordinal 1. A supplied two-provider catalogue selected 11 via the original active private directory and 22 via the retained store directory after FORCE. These IDs come from the controlled catalogue. With a fatal first probe both finite steps failed without changing the ledger. Treating that same probe as an optional miss selected fallback 42 in each case. A resident with ID 7 bypassed both outcomes. The separate parent Nix experiment exercises the actual loader and provider files. [File-level controls](Real.lean) · [Historical loader fixture](../../../../lean-api-audits/ordered-edit-observation/retag/validity/nix-bash.json)

To reproduce, use SDK 4.29.1 and the 912 product prefix named in the manifest. Set `SDK` and `PRODUCT` to their absolute paths. Supply the original Bash with SHA-256 `7645d8a9d01ee94760f41a829ed77efd1fc248ad8ce55c5f4cc326761710d519` and the pinned 2b4b49d C++ reference, or supply the verified prepared pair directly.

```sh
python3 fixtures.py "$ORIGINAL_BASH" "$REFERENCE_PATCHELF" "$WORK/inputs"
./verify.sh "$WORK/inputs/after-set" "$WORK/inputs/after-set.out"
```
