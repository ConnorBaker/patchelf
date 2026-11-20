# Independent exact-Git-blob NODEFLIB check

Exact **d53197a7ed6bf015e7990c9715de2b172ac89cce** NoDefaultLib source passes fresh module compilation and whole-module axiom auditing on **both Lean4.29.1 and4.36.0-rc2**. Its Git blob has SHA256 **cae77cabcea0a7a6d1b1e81ebc98c8517ad57c2a5538e05ed367a48bf79a88c3**,4182bytes,95physical lines, and a final newline. The bytes copied directly from `git show` equal the worktree file. This independently confirms the existing `../bit-absorption.json`; it does not silently replace its original evidence.

[Exact source](exact-source.lean), [source identity](source.json), [receipt/all artifact facets](verification.json), and [raw compile/audit/negative records](evidence.tar.gz) bind the result. Fresh compilation uses one new actual module over nine coherent lower project modules per SDK. The audit selects declarations by **actual imported module index**, rather than a hand-maintained list of theorem names. All **six** declarations it owns, including the private absorption theorem and all public observables, have only `propext`/`Quot.sound` dependencies. The actual imported project cone has ten modules; no reverse caller or native executable is rebuilt or replayed here.

| Experiment, both SDKs | Observed result |
| --- | --- |
| Exact committed three-line proof | Full NoDefaultLib compile0; six-owned audit0 |
| Change only `simp +contextual` to `simp` | Compile1, same unsolved implication |
| Controlled original six-line proof from e399c770 | Compile0; public `.olean` and IR equal the committed proof; private/server facets differ |

The omission leaves `∀ i hi, y.toBitVec[i] = true → x.toBitVec[i] = true ∨ y.toBitVec[i] = true`. Contextual simplification discharges that implication using its introduced hypothesis. It also uses the existing UInt64/BitVec simplification laws; no new tactic dependency or native axiom is introduced. This source improvement **already works on4.29.1** and therefore provides no upgrade-specific benefit. The local module falls98→95physical lines, without changing its statement or runtime operation; this is not whole-port concision acceptance.

Controlled facet comparison uses the same SDK, lower imports, compiler options and canonical module name. It demonstrates why the public `.olean` hash alone cannot identify proof/source bytes. The older4.36 Lake-built six-line artifact has additional invocation differences, so its differing public/IR hashes are separately labelled historical and are not attributed solely to the proof. Equal public facets/IR are diagnostic observations, **not authority to reuse source-reverse callers without their required consistency checks**.

## Replay

For each SDK, provide its corresponding established coherent production-parent artifact root:

```sh
python3 replay.py --repo /path/to/repo-containing-d53197a7 --sdk /path/to/lean-4.29.1-linux_aarch64 --parent-imports /path/to/429-parent/lean/.lake/build/lib/lean --out /fresh/exact429
python3 replay.py --repo /path/to/repo-containing-d53197a7 --sdk /path/to/lean-4.36.0-rc2-linux_aarch64 --parent-imports /path/to/436-parent/lean/.lake/build/lib/lean --out /fresh/exact436
```

The portable wrapper itself was executed successfully with both pinned SDKs: compile0, complete module audit0, intentional omission1, and the controlled facet assertions pass. It reads exact Git bytes without stripping the final newline, curates only the nine required project parents, records all their artifact hashes and checks them after execution. All newly emitted facets are separate files. The4.29 parent is the coherent c7 production build; the4.36 parent is the independently fresh current-join migration. Their exact paths/source hashes and actual dependency facets are retained in the receipt. No global SDK/configuration or selected production source is changed.

Initial audit-harness failures (package-prefix fallback and a module name incorrectly quoted as a declaration) remain in the archive; the committed NoDefaultLib source itself never failed. Optional-omission and six-line source variants are kept separately. The complete caller/CLI ancestry, native behavior and full SDK migration conclusions remain those of their respective separately pinned trials.
