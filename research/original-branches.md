# Source index of the original patchelf branches

On 2026-11-19 at 19:56 UTC the fork advertised three heads. Its default `master` and NixOS `master` both resolved to the upstream 0.19.3 tag, `2b4b49d36b62690860414dd127f567be4f1f3208`. The upstream query for a branch literally named `unstable` returned no ref. The checkout's local `master` and its cached `origin/master` still pointed to `d0f70eea5397606c486857e0a105e53ec123904a`, 106 commits behind. The following distinctions matter when using these branches as evidence. [Fork](https://github.com/ConnorBaker/patchelf) · [upstream tag](https://github.com/NixOS/patchelf/tree/0.19.3)

### The two versions of master

The checkout's older C++ writer has distinct library and executable section rewrite paths. Its symbol rename already rebuilds GNU hash before SysV hash. At the advertised master, section relocation also follows `DT_VERDEF` to the new address of `.gnu.version_d` and follows the three initializer/finalizer **array** sections. The corresponding function pointers have different meaning. The resolution-cache producer skips NEEDED strings containing a slash, emits a speculative directory hint for some search components and emits an exact path only after a readable-file check for other components. Those alternatives are observable by consumers. [Old writer](https://github.com/ConnorBaker/patchelf/blob/d0f70eea5397606c486857e0a105e53ec123904a/src/patchelf.cc#L1184) · [old hash order](https://github.com/ConnorBaker/patchelf/blob/d0f70eea5397606c486857e0a105e53ec123904a/src/patchelf.cc#L2265-L2266) · [relocation roles](https://github.com/NixOS/patchelf/blob/2b4b49d36b62690860414dd127f567be4f1f3208/src/patchelf.cc#L1428-L1450) · [cache producer](https://github.com/NixOS/patchelf/blob/2b4b49d36b62690860414dd127f567be4f1f3208/src/patchelf.cc#L2431-L2453) · [native consumer comparison](denotation/cache/proposed-native-loader/README.md)

### Fork branch `vibe-coding/lean-formalization` at `2bcdf14`

This one-commit branch adds seven research files and no Lean sources. The C++ and test trees are identical to the older local master. Its linking analysis distinguishes the search priority of RPATH and RUNPATH. Its invariants chapter identifies GNU reordering and relocation-index repair, and lists `DT_VERNEED` and `DT_VERSYM` as transported references. Reading the current writer reveals a material update to that historical list, `DT_VERDEF`. The upstream regression forces the section to move and compares the relocated version definition and the dynamic pointer. Use this branch to identify consumers and possible counterexamples. Give individual claims the scope of their cited revision. [Search semantics](https://github.com/ConnorBaker/patchelf/blob/2bcdf149d656113698b62fa8393cf517c2a93f82/research/03-dynamic-linking.md#L289-L312) · [reference inventory](https://github.com/ConnorBaker/patchelf/blob/2bcdf149d656113698b62fa8393cf517c2a93f82/research/04-patchelf-invariants.md#L77-L94) · [hash consequences](https://github.com/ConnorBaker/patchelf/blob/2bcdf149d656113698b62fa8393cf517c2a93f82/research/04-patchelf-invariants.md#L258-L272) · [upstream test](https://github.com/NixOS/patchelf/blob/2b4b49d36b62690860414dd127f567be4f1f3208/tests/verdef-relocate.sh#L30-L99)

### Fork branch `vibe-coding/pure-ir-migration` at `82271d0`

The two fork lines share `d0f70ee` as merge base, with respectively 1 and 96 unique commits. The migration branch contains 60 Lean files and 22 research files. Six of the seven initial research files remain byte-identical, the overview changes, and 15 documents are added. The historical specification proposes fourteen operations with intended-field and validity theorems. In the implementation, `encodeWith` first synchronizes string-table size, then keeps an already admitted layout or grows at EOF and synchronizes address tags, then emits bytes. The adapter's two named round-trip theorems establish the header and program-header projections for a successful conversion. Their statements illustrate exactly which observer each proof covers. [Specification proposal](https://github.com/ConnorBaker/patchelf/blob/82271d055969d91051bd084d8c67c52669a0e95d/research/REWRITE-SPEC.md#L44-L52) · [encoder](https://github.com/ConnorBaker/patchelf/blob/82271d055969d91051bd084d8c67c52669a0e95d/lean/Patchelf/Elf/Encoder.lean#L864-L892) · [adapter laws](https://github.com/ConnorBaker/patchelf/blob/82271d055969d91051bd084d8c67c52669a0e95d/lean/Patchelf/Elf/AdapterRoundtrip.lean#L90-L99)

A concrete limitation appears at the executable client. The typed rename rebuilds SysV for the intermediate symbol order. The CLI subsequently applies the GNU permutation and remaps relocation indices, then emits bytes without rebuilding SysV for that final order. Permutation can therefore invalidate SysV lookup even when all name offsets remain in bounds. Current native controls and the current executable fix exercise that distinction. [Typed rename](https://github.com/ConnorBaker/patchelf/blob/82271d055969d91051bd084d8c67c52669a0e95d/lean/Patchelf/Elf/Ops/RenameDynamicSymbols.lean#L88-L98) · [old caller](https://github.com/ConnorBaker/patchelf/blob/82271d055969d91051bd084d8c67c52669a0e95d/lean/Patchelf/CLI.lean#L518-L535) · [comparison and exact evidence](architecture-comparison-evidence.json)

### Local audit and integration lines

- `audit/lean-upstream-parity` points to exactly `82271d0`. It is another name for the original migration snapshot.
- At the mechanical rebase `994e9c1d8cbf4d373b8426083ff32572e68d397e`, 96 commits sit above upstream 0.19.3. The entire `lean` and `research` trees match `82271d0` byte for byte. The entire `src` and `tests` trees match upstream 0.19.3. This reconciles history and leaves the original Lean behavior intact.
- The later `audit/lean-rebased-upstream` snapshot examined here is `c8d57416edfc845062ca31cccae3f967701d3ea6`. Its production CLI selects map replacements from original symbol names and applies the same permutation to their dependents. Shared finalization rebuilds SysV after GNU. The production toolchain file still pins Lean 4.29.1. Separate formal research and release experiments have their own recorded compilers and supported profiles. [Map client](../lean/Patchelf/CLI/Maps.lean#L99-L131) · [shared finalization](../lean/Patchelf/CLI.lean#L578-L585) · [production toolchain](../lean/lean-toolchain) · [proof and production decision criteria](denotational-design-review.md)
- Local `fix/*`, `parity/*`, `integration/*` and `test/*` refs are working lines. They do not appear among the three fork heads. Use the recorded integration revision to determine which of their changes reach an executable. Branch names alone cannot establish inclusion.

### Reproduce the attribution

Run these commands in a clone with the local audit commits available. The first two query moving refs. The remaining commands inspect immutable commits. Identical Git tree IDs include every tracked descendant.

```sh
git ls-remote --symref origin HEAD 'refs/heads/*'
git ls-remote upstream refs/heads/master refs/heads/unstable 'refs/tags/0.19.3*'
git merge-base 2bcdf14 82271d0
git rev-list --left-right --count 2bcdf14...82271d0
git diff --name-status 2bcdf14 82271d0 -- research
for rev in d0f70ee 2bcdf14 82271d0 994e9c1 2b4b49d; do
  git ls-tree "$rev" -- src tests lean research
done
git show c8d57416:lean/Patchelf/CLI/Maps.lean
```

### Whole-port source comparison on November 21

The original migration at `82271d0` and its mechanical rebase at `994e9c1d` each contain 60 tracked Lean files, 25,081 physical lines and 22,716 nonblank lines. The previous runnable selection `9f5a1092` contains 122 files, 35,261 physical lines and 31,716 nonblank lines. The unselected i386 candidate `fe6e3bea` contains 122 files, 35,334 physical lines and 31,782 nonblank lines. These counts include every `.lean` file under `lean/`, including tests and build declarations. They exclude native support and separate research proofs. In the selected tree GrowEOF is 1,116 lines shorter than the original, while ClassPlacement and ClassPathSlot add 813 and 794 lines for the class-specific route. Added coverage has increased the whole-port total by 10,180 physical lines. Whole-port concision remains an open design obligation. [Current implementation and acceptance scope](current-plan.json)

The normal-Lake direct-construction comparison `535516a28` has 168 tracked Lean files, 38,543 physical and 34,726 nonblank lines. Against its direct FE6e parent this adds 46 files, 3,209 physical lines and 2,944 nonblank lines. Against the original port it adds 13,462 physical lines. The development buys an executable source-qualified i386 path and includes proofs connecting its word schedule to an older allocator. Any acceptance on concision needs an accounting of the source and proofs retained after migration. [Design and costs](current-plan.json)

Previous selection `15b0830e7` contains the executable source at `f6645b382`. Across all tracked Lean files it has 156 files, 37,445 physical and 33,710 nonblank lines. Current selection `65bec87d1` contains the executable source `4bc35930` and has 157 / 37,304 / 33,603. Both are larger than the original migration. [Public semantics](production-cli-parity/foreign-official-mips-pages/osabi-path/nonmips/composed-i386/source-assessment/direct-construction/normal-product/semantic-stage/package-set/README.md) · [Combined build](production-cli-parity/foreign-official-mips-pages/osabi-path/nonmips/composed-i386/on-d9e9/retained-names/imports/combined/direct-native/shorter/combined-rel-grow/README.md).

### Completed local experiment branches

On November 21, 21 completed local experiment branches from November 19–20 were retired. The archive tag `archive/patchelf-completed-local-branches-20261121` preserves every tip as an ancestor and records the original names and full object IDs in `branches.json`. Use `git show archive/patchelf-completed-local-branches-20261121:branches.json` to inspect the inventory and `git branch <original-name> <recorded-object-id>` to restore a label. None of these branches had a worktree or tracked a remote. The original fork heads, the checked-out audit branches, the runnable integration branch and current experiments remain available. This removes obsolete branch labels and preserves the underlying Git data.
