# Current production join on Lean 4.36

**Exact c7e8e2344a0999bea525afee678aff1b0bfcfadd builds the full default library and normal executable on Lean4.36.0-rc2.** Both the clean-project build and warm repeat finish286jobs. A strict library-plus-Main audit passes **7020 project-owned declarations**, permitting only `propext`, `Classical.choice`, and `Quot.sound`. Deprecation/linter warnings remain.

The trial is isolated at `/tmp/patchelf-current-production-sdk436`. It leaves selected production unchanged. OriginalCli7802da01 is retained; only its exact same-source/same-SDK artifacts are warmed from the first migration. **No project artifact is reused.** A second independent cold verification build was not performed. [Receipt](verification.json), [complete inventory](source-artifact-inventory.json), [exact patch](migration.patch.gz), [compiler/Lake records](lake-build-records.tar.gz), and [original controls/logs](evidence.tar.gz) bind the result.

## Code and actual library benefit

The previous proof-only adjustments apply cleanly; current production needs no additional compatibility repair or alternative implementation rebase. The patch changes16Lean modules plus toolchain, **+62/−58 lines**. Complete tracked Lean inventory is **100files30550physical/27528nonblank →30554/27531**. Five auxiliary/config/test sources have no default-target `.olean`; the95default project artifacts are individually pinned. Original public operation definitions and public theorem statements are intentionally retained; no universal source/binary cross-compiler equivalence theorem is claimed.

The proof-only changes normalize dependent Array indices and operation definitions explicitly, use the renamed `int_toBitVec_meta` simplifier collection, and replace failed bitmask simplifier inference with one private lemma. Three formerly expensive factor capstones pass at default200k; the main factor module takes129seconds here. This is not a controlled compile-time improvement comparison between identical trees. There is no raised heartbeat option or production Mathlib dependency.

This successor **integrates** the previously tested kernel-checkable NODEFLIB proof. `UInt64.toBitVec_inj`, `BitVec.eq_of_getElem_eq`, the bitwise element lemmas and four Boolean cases replace `bv_decide`. Its six-line proof body removes the old meta import; the initial migration's extra ordinary bitblast import is unnecessary. It eliminates the sole generated native-axiom family found in the earlier trial. The exact same minimal proof passes on **both4.29.1 and4.36**, reporting only `propext`/`Quot.sound`; this trust improvement does **not require upgrading Lean**. The entire actual NoDefaultLib module also compiles on4.29.1 against current production imports. Its standalone source-only successor is **e399c7705e09b1c5e084fa7c75ee8d7a4c203a20**, one file+6/−2, supplied separately for production integration. No duplicate4.29native rebuild was performed here.

## Actual current-compiler comparisons

Baseline is the independently built c7 normal executable `06db2ba6d9c5b17206b9e7e4585e4a57a1d422330e58d60d17e2dae77f2ed88f`. Migrated normal executable is **`550451804812e6e0d80baa38aa0d8a866d66b1edf991f173aacfd107d8d964df`**. All frozen build inputs and the final native hash remain unchanged after the warm repeat.

* **25** previous diverse source/request cases are freshly paired using the two current binaries: exact exit/stdout/stderr/emitted hashes and normal re-read queries agree. They include crossed path modes, new spelling, raw-byte NEEDED names, live relocation operands, PPC output and removal. Successful i386 cases retain the existing three-provider-world guest comparisons; PPC remains static/query evidence here. Actual accept/refuse counts are in the archived report, not transferred from b83.
* **Six** absent/RPATH/RUNPATH × remove/present-empty controls compare exactly after excluding the executable's own hash. Exact target hashes, path tags and guest results match.
* **Nine targeted version source cases** are freshly reproduced from unchanged commit9b657a25 scripts: five external lookup routes, three shared/disjoint definition cases, and the mapped version-requirement source. All recorded source/output bytes, indices, hashes and native lookups agree across compilers. This counts source cases: the existing requirement script runs its editor twice, so it is not nine unique command invocations per binary.

The mapped requirement source now gives sourceguest35→edited88 with NEEDED and the version filename both `other.so` on **both** current compilers. The prior b83 failure is not incorrectly transferred to c7.

The legitimate known **definition** negatives remain: the shared and independently mapped shared-word cases return command0 but change the elected version name from `old.so` to `V2` while leaving its hash unchanged, losing actual `answer@old.so` lookup35→92. The disjoint control retains35. Both compilers emit identical respective files and diagnostics. The SysV-empty source already fails lookup before editing; it is an absence/control branch, not a successful source observation or ABI-validity claim. No historical0fc result is substituted for these fresh c7 executions.

These **40 finite cases** demonstrate migration fidelity, including known semantic failures. They do not establish whole upstream parity, full ELF/ABI validity, universal runtime equivalence, source-useful operation correctness, or whole-port concision. The subsequent independent whole-suite comparison below uses both frozen executables.

## Whole host and guest suites on the migrated executable

The normal executable built on Lean 4.36.0-rc2 passed **78 repository cases, with zero failures and one skip**. Across the original 74 upstream host cases it passed **65, with zero failures and nine skips**. Every individual verdict agrees with the earlier c7 build on Lean 4.29.1. All 18 malformed-ELF comparisons meet upstream’s tested diagnostic expectations; twelve stderr strings match C verbatim. The independently run x86 guest scripts also pass four out of four. All seven strip-related guest runs return 46, with identical output-file hashes at the corresponding stages. Both additional same-working-directory rewrites produce byte-identical files. Thirteen supplemental runners completed, including PPC64 with two musl loaders. The six constructive cache edits, 21 compound routes, nine dormant-cache cases and native retained-note/provider comparisons give the same recorded observations. [Immutable case, fixture and executable comparison](host-guest-rc2.json.gz).

This verifies the migration as a pair of changes: the newer SDK and the production source patch. The trial checkout’s underlying Lean tree matches c7; all 196 original build input hashes and the exact archived patch bytes were independently rechecked. The patch changes 16 Lean modules and the toolchain file. A successful trial adds evidence for upgrading on this operation set. The known version-definition and dormant-NOTE correctness issues of c7 remain separate from compatibility with this SDK. [Exact patched source](migration.patch.gz), [native build and costs](verification.json).

## Reproduction

Use explicit SDK, source repository, immutable source worlds, guest emulator and sysroot:

```sh
python3 build.py --repo /path/to/repository --sdk /path/to/lean-4.36.0-rc2-linux_aarch64 --work /fresh/current-migration
python3 paired-corpus-current.py --baseline /path/to/c7-patchelf-429 --candidate /fresh/current-migration/lean/.lake/build/bin/patchelf --worlds /path/to/b83-worlds --qemu /path/to/qemu-i386-static --sysroot /path/to/i686-sysroot --out /fresh/paired
python3 compare-versions.py --baseline /path/to/c7-patchelf-429 --candidate /fresh/current-migration/lean/.lake/build/bin/patchelf --cases ./cases --world /path/to/mapped-gnu-role-world --qemu /path/to/qemu-i386-static --sysroot /path/to/i686-sysroot --out /fresh/versions
```

The scripts pin the current baseline hash. The exact six-case `empty-middle.py` invocation and all raw records are in the archive. Export fixtures and scripts in `cases/`, `loaded-version-need.py` and `empty-middle.py` are reused unchanged from9b657a25; no new decoder/scanner or ELF transformation is introduced. The new comparison wrapper only invokes those existing readers/CLIs and compares JSON. Raw scripts normalize their documented temporary library path in lookup diagnostics; the broad paired harness normalizes only the output filename in guest stderr and retains raw stderr. Source hashes are rechecked, output files are physically distinct, and refusal sentinels remain checked.

`build.py` is syntax/patch checked but not independently cold-replayed; the actual shell build commands and original successful exits are preserved. The archive also preserves clean prior-patch application, both kernel-proof compiler checks, actual4.29module evidence, and separately executed baseline records. Original failed SDK attempts remain immutable in the first migration packet.
