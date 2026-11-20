# Production SDK migration trial

The exact production Lean tree shared by b83eba6c and d1b316b9 builds its full default library and normal executable on Lean **4.36.0-rc2**, retaining Cli **7802da01**. This is an isolated migration experiment, not a selected production upgrade or upstream-parity acceptance.

[Patch](migration.patch.gz), [source/artifact census](source-artifact-inventory.json), [receipt](verification.json), [Cli census](cli-source-inventory.json), and [compressed original evidence](evidence.tar.gz) pin the result. Source base is d1b316b9fed50f9cc3f2bd916671401e43134b93; its `lean` tree equals b83eba6c's 9dc085ac9d05ab3563b43e53f77ed007eb3cbe2b. SDK commit is b35cb10cf2ced51a2fd1880cfdbf75c71ab7a35a. No Mathlib is imported by production.

## Build and code cost

`production-build-17-defaults.log` and the frozen warm repeat `production-build-18-frozen-warm.log` both finish **274 jobs**. The normal executable SHA256 is `73fdb4bb4d0ab10f7bcd3a367beea4c0e1f881b416dd36a184ddf329dbf1acb6`. This is one source-consistent, progressively repaired build from SDK-clean project artifacts, followed by a warm repeat; it is **not an independent second cold build**. Deprecation/linter warnings remain.

The patch changes 16 Lean modules plus `lean-toolchain`, +57/−56 lines overall. Complete tracked Lean inventory (including lakefile and auxiliary/tests) is **96 files, 29653 physical/26701 nonblank → 29654/26701**. This is +1 physical and zero nonblank, not a whole-port concision result. Default targets produce 91 of those source-file artifacts; AxiomCheck, lakefile and three auxiliary/test files are outside that default artifact inventory. Artifact paths and hashes are recorded individually. No old 4.29 project `.olean` was copied into the migration build.

Repairs use the renamed `int_toBitVec_meta` simp collection, explicit dependent-array size/index normalization, simultaneous simplification where partial unfolding becomes ill typed, and explicit normalization of three operation definitions before applying existing factor theorems. A private five-line bitmask lemma replaces failed simplifier inference. No executable transformation definition or public theorem statement was intentionally changed; this is source inspection, **not a universal cross-compiler equivalence theorem**. Final code has no increased heartbeat option: all three formerly timing-out factor capstones now pass default200k.

The new ordinary import `Std.Tactic.BVDecide.Bitblast.BVExpr.Basic` makes generated tactic-checking code visible under the new module system. This adds an external standard-library import edge; it is not project-source retirement. Cli's original commit compiles unchanged (8 jobs); the incomplete older Cli checkout failure is preserved, rather than presented as incompatibility.

## Proof trust, separately

The full library+normal Main inventory visits **6800 project-owned declarations**. Exactly three depend on one generated native `bv_decide` axiom: private `or_and_same`, that axiom itself, and `noDefaultLib_observable`. Therefore this is **not a std3-only audit pass**. The original 4.29.1 artifact's same public observable also reports its native `bv_decide` axiom (`baseline-nodefaultlib.log`). The pinned SDK documents this compiler trust in `src/lean/Lean/Elab/Tactic/BVDecide.lean:65–67`.

[KernelBitwise.lean](KernelBitwise.lean) proves the identical UInt64 identity using the actual UInt64→BitVec injection, bitwise element laws and four Boolean cases. It compiles and reports only `propext`/`Quot.sound`. It is an additive comparison, **not silently substituted into the final migrated production build**. [AuditInventory.lean](AuditInventory.lean) reports all nonstandard dependencies without treating them as success. The strict first audit rejected the native axiom; that failure is retained. A full old-library inventory was stopped after the focused baseline declaration audit succeeded; no full old std3 census is claimed.

## Actual paired commands

`paired-02/report.json` records **25** exact normal-CLI pairs against b83 binary `333bba8a281bedc61af8cf65b8eda98b73777d05cdc04143bbbb98396f6523c2`: 22 accept and 3 refuse. They cover crossed RPATH/RUNPATH views, new spelling, byte-valued NEEDED arguments, relocation-word aliases, PPC NEEDED output, and removal. All status/stdout/stderr/output hashes and re-read queries match. Twenty-one successful cases also compare the real i386 loader/program in three provider environments. The PPC case is byte/query evidence, not a PPC guest execution in this harness.

`empty-01.json` adds **six** paired commands (absent/RPATH/RUNPATH × removal/present-empty); all six match, including target hashes and guest results. These **31 commands are not whole official/local suites**. Exact source hashes and byte-argv hex are retained. Only guest diagnostics' emitted destination filename is normalized to `<ELF-FILE>`; raw guest stderr remains in the archive. The initial filename-only comparison failure is preserved. Inputs and outputs are distinct and input hashes are checked after execution.

Root's independent `root-known-version-negative.json` is a separate negative correctness control: both SDK binaries produce `69b307c112851346243c9db56ddd412a117ebda3970a2cb966ba3e098a44997d`, changing the real versioned dependency fixture's guest result35→127 with the same glibc `needed != NULL` assertion. Migration fidelity does not repair that known operation bug.

## Reproduction and preserved limits

From a repository containing the base commit, with an explicit recovered AArch64 SDK:

```sh
python3 build.py --repo /path/to/repository --sdk /path/to/lean-4.36.0-rc2-linux_aarch64 --work /fresh/migration
python3 paired-corpus.py --baseline /path/to/b83-patchelf --candidate /fresh/migration/lean/.lake/build/bin/patchelf --worlds /path/to/b83-worlds --qemu /path/to/qemu-i386-static --sysroot /path/to/i686-sysroot --out /fresh/paired-output
```

The paired harness accepts explicit fixture roots; fixture generators/provenance are the selected b83 `shadow-provider/joined-roles` and `needed-owner-integration/ppc-extension-b83eba6.json.gz` receipts. It does not fabricate reduced packets. The six extra controls reuse `research/production-cli-parity/runpath-runtime-refinement/shadow-provider/empty-middle.py`; its invocation and input pins are in archived evidence. Build.py is a portable recipe, syntax checked here; a second cold replay of that wrapper was not performed.

Original compiler failures, default-budget timeouts, malformed local-option/parser attempts, an explicitly terminated obsolete compile, failed diagnostic elaboration and the first comparison attempt are preserved. Intermediate patch/limit files are historical attempts, not final authority. In particular, the planned800k option never yielded a valid accepted build and is absent from the final patch. Repeated working-directory mistakes were corrected with absolute paths and frozen build-input hashes. None of this evidence establishes whole ELF validity, loader adequacy, arbitrary argument compatibility, whole upstream parity, or concision acceptance.

The portable patch is gzip-compressed to avoid treating unified-diff context markers as source whitespace errors; its decompressed SHA is separately pinned.

### A core simplifier rule also shortens the kernel proof

The NODEFLIB observer needs `(x ||| y) &&& y = y`. On both Lean 4.29.1 and 4.36.0-rc2 the actual module compiles with its original ordinary imports and this proof body:

```lean
  apply UInt64.toBitVec_inj.mp
  apply BitVec.eq_of_getElem_eq
  simp +contextual
```

Plain `simp` leaves an implication in which the hypothesis already supplies the right disjunct. Contextual simplification uses that hypothesis at each bit. Compared with the kernel proof at e399c770, this removes three physical lines and the explicit case split over both bits. Root compiled the complete actual module with warnings as errors against both SDKs and independently imported its object to audit the public observable. Both report only `propext` and `Quot.sound`. The first audit attempt used an inline `#print axioms`, which 4.29.1 rejects in an explicit module; the successful check uses a separate importing file. The compiled proof feeds the ordinary observer; it changes no runtime definition. [Actual source and two-SDK results](bit-absorption.json)

### Byte-valued dependency names on 4.36.0-rc2

The ordinary editor normalizes dependency names with the executable `ClassView.nameSet`. Its existing theorem uses a project-local `LawfulBEq ByteArray` instance to simplify duplicate removal. We extracted the exact definition and membership proof, removed the local instance and compiled them with warnings as errors. The pinned production SDK 4.29.1 leaves the duplicate-removal membership goal unsolved. Core 4.36.0-rc2 discharges it and also supplies the generic equality and reflexivity facts used by the file-publication proofs. On that SDK, `names.eraseDups.mergeSort` uses the library's unsigned byte-array order. We proved it returns the exact same **ordered list** as the old explicit comparison for every list of byte arrays. This trial checks the definition and theorem on both SDKs. The earlier whole-SDK migration used a different product source. [Extracted consumer and equality proof](NameSet.lean) · [Pinned Lean byte-array order and equality](https://github.com/leanprover/lean4/blob/b35cb10cf2ced51a2fd1880cfdbf75c71ab7a35a/src/Init/Data/ByteArray/Lex.lean#L39).
