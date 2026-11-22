# Native proof-carrying version-repair comparison

Candidate **e464177c073e47266f97b71b8ed4e8a1efbe2530**, parentcd612d0a3, changes only `PathOccurrences.lean` and `PathVersionPlacement.lean`: +12/−8, net **+4 physical lines** against selected7a executable sources. The shared placement callback becomes result-polymorphic. `validatedRepair` carries the already-computed validation equation with the output bytes; the existing `repairVersion` API projects the bytes. The independently checked source/result proof and client-cost comparison remain owned by the sibling `generic-repair` packet. This receipt reports the actual normal native; it is not a loaded-image safety correction.

**The open Linux-main defect is reproduced.** Suite case77 fails on both selected7a and this candidate: FORCE succeeds and default validation passes, but the actual loaded RX byte changes from53 to0; the observed glibc byte remains0. Output files match across the two editors. Passing earlier cases does not override that newly exposed failure. [Independent suite](suite-reference.json)

The sole clean normal `lake build patchelf` completed298jobs on its first invocation. No original7a AOT/trace donor survived its fully released cleanup; the producer reused the authentic complete7a ledger and archived executable as comparison authorities, not imaginary reusable objects. No baseline rebuild or parallel product build occurred. All candidate source-reverse clients were rebuilt. Before the first build, the by-value Git archive included `lean`, `tests` and root`version`; the producer authenticated every project include-str/bytes dependency, lakefile, pinned manifest, toolchain and C FFI input. Cli was privately cloned without hardlinks at7802da01beb530bf051ab657443f9cd9bc3e1a29; SDK4.29.1. [Inputs](source.json) · [Build](build.log)

Native SHA256 **33d4a35888d27970d12f9ffd7a2e17e07a7069be88ecb03d467db7f5e5263d53**,161,700,112bytes, +5,048bytes against selected7a SHA399cf648cddfae5bc766241c4f680c25f5f1d3d39f33af5f621c94f3f891a5b6. Both `--version` reads returned0.19.3. The Main cone is146modules, **34,386physical /30,809nonblank lines**,343direct project/Cli edges,2,834actual transitive compilation bindings,436distinct physical imported-artifact paths and148AOT/link objects. Root independently rehashed all146Git sources, every facet, setup/C/module binding, object and native. [Ledger](main.json.gz) · [Verifier](bindings.py) · [Result](bindings.log)

Complete ancestry comparison finds two changed source/facet/C modules and four further modules with changed original compiler bindings. Only two AOT objects change; all other generated C and objects match the sealed7a hashes. Every candidate module was freshly compiled; unchanged output artifacts alone were never used to skip a required reverse rebuild. [Exact delta](transport-from-7a.json)

## Actual repaired command and emitted C

The three source-qualified real repair controls run through literal normal `--set-rpath '$ORIGIN/new' --output DEST SRC`. Tail-equal and tail-different succeed with the same complete bytes on both editors; pointer-different refuses with the same diagnostics and preserves the sentinel inode/mode/mtime. Inputs stay unchanged. Eight alternating pairs per case plus one warm-up per binary/case gave54checked commands. These measurements include complete process startup, dispatch, file IO, computation and exit, with CPU17affinity and other host work continuing. No speedup is established. [Samples](repair-bench.json) · [Actual executed script](repair-bench-run.py)

| Source | Selected / candidate median wall ms | Median paired wall ratio | Selected / candidate median child CPU ms |
| --- | ---: | ---: | ---: |
| tail-equal |33.79 /34.77|1.043|32.16 /32.91|
| tail-different |34.72 /35.74|1.032|32.08 /32.70|
| pointer-different |43.49 /44.78|1.025|41.85 /42.60|

Tail-equal paired ratios range0.47–2.62; these noisy finite timings do not establish a general slowdown either. Stable by-value originals are in `repair-inputs.tar.gz`. To rerun the complete measured path, extract that archive to a fresh directory and run:

```sh
python3 repair-bench.py --native /abs/e464-native --selected /abs/7a-native --inputs /abs/extracted --work /abs/fresh-work --report /abs/report.json --cpu 17
```

The carried proposition has no runtime payload field in the generated successful result. This does **not** mean all emitted C is identical. The `validatedRepair` constructor matches old `repairVersion` after only the declared function-symbol renames. Its acceptance callback, `checkOrRepair` and generic repair core have different C; the successful `Except` projection includes conditional constructor reboxing. The retained byte-returning public compatibility wrapper also adds C. Actual full generated files and balanced-brace extracted bodies/diffs are saved, with exact source hashes matching the native ledger; the old full C matches the sealed7a ledger. [C comparison](c-pairs.json) · [Bodies and full compressed C](c-pair-evidence/) · [Actual build comparison script](c-pairs-run.py)

```sh
python3 c-pairs.py --output /abs/fresh-c-comparison
```

This compiler-free replay rechecks the paired archived C, preserving body/constant/variable differences; it normalizes only explicitly listed symbol renames. It was run clean and reproduced `c-pairs.json` exactly. It is a byte comparison of generated code, not a semantic equivalence proof for C.

## Commands, failures and package controls

Shared26actual native/source-fact publication checks matched7a, including OS40/43/96, conflicting[40,97), late EFBIG/8192-byte write, failed destination open, completed write followed by failing chmod, GNU/plain/adaptive/tight placement, stock libzstd and no-clobber/default. These are synthetic declared OS-owner boundaries over pinned real libzstd. No atomic-publication claim follows: late failures can leave destination changes. [Events](native-controls.json) · [Log](native-controls.log)

Normal API/earliest10checks and independent warning20records match7a exactly, including GNU NameGap refusal ordering, trailer identity, bad linked declaration and `/dev/full`. Warning label`6873`is the inherited candidate slot, not the actual executable revision. [API](api-commands.json) · [Warnings](warnings.json)

Suite owner receipt **a0ce2f1f0b25dda254e719e37d4f28417570e5cd** contains all164historical cases, property checks,42installed outcomes, alternate-pool6, prior cache/object/foreign probes and4package contexts matched to7a, plus the separately expected case77failure on both. It owns the sole decompression-verified permanent archive `verified-native/33d4a35888d27970d12f9ffd7a2e17e07a7069be88ecb03d467db7f5e5263d53/patchelf.zst`, compressed SHA61215663cd2e677ce4b2221f2952be884620c077a9fe737abf57a64494b7c491,38,586,430bytes. [Suite/archive reference](suite-reference.json)

```sh
python3 replay.py --native /abs/e464-native --selected /abs/7a-native --installed /abs/pinned/libzstd.so.1.5.7 --report /abs/report.json
```

This Linux Python/strace replay uses existing checked-in fixture generators/event harness, validates binary/input hashes and removes private scratch. No compiler or qemu is required. `portable.json`/`portable.log` record its clean26control pass.

## Custody

All external native/proof borrowers released. At root's explicit request, one authenticated normal AOT tree remains held for the single pending contextual semantic successor: publication_projection owns the source/VM candidate, retained_laws supplies a placement comparison, and this lane remains sole native owner. The one tree is `/tmp/patchelf-repair-evidence-native-w_stncur/product/lean`, with its complete ledger/source inputs beside it. It will be reused through the actual causal reverse or transferred to one named owner and retired when that successor finishes. Redundant private baseline/control/benchmark scratch is removed separately after a fresh bounded guard. No integration or research-controller mutation, product branch or worktree is involved. No promotion is claimed.

Partial cleanup completed2026-11-22 03:25UTC after root and all comparison borrowers released. Fresh bounded pre/post guards found no incoming links, pointers or active processes to the64disposable sibling entries. Removed192regular files, reclaiming **200,962,048last-link allocated bytes**; zero shared allocation counted.407protected process FD directories were inaccessible, disclosed rather than interpreted as a whole-machine clearance. The single `product/` AOT tree plus `source.json`, `main.json.gz`, `bindings.py`, `packet-path` and owner marker are deliberately retained for root's named pending contextual successor. Its436imported artifact hashes and native hash were rechecked after cleanup. Source/SDK/user workspaces, permanent native archive and compact evidence remain. [Partial cleanup](ephemeral-cleanup.json) · [Scope/targets](ephemeral-cleanup-targets.json) · [Before](ephemeral-cleanup-pre.json) · [After](ephemeral-cleanup-post.json)
