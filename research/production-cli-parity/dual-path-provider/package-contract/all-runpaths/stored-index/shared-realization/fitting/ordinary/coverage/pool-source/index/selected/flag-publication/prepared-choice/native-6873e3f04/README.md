# Normal native prepared-choice comparison

Frozen executable source **6873e3f040aa5ef8ba8137538be337e4e7ffcfdc**, parent **5590f961fc7df9b15231fef3d6002f5d1c09f028**, was built once with the normal `lake build patchelf` target (298 jobs), Lean 4.29.1 and Cli 7802da01beb530bf051ab657443f9cd9bc3e1a29. Source was a private by-value Git archive, with a private pinned Cli checkout. No integration reference was changed.

This is the actual ordinary CLI, not a replacement writer. The Flags change separates prepared output choice from publication while consuming the existing requested/retained/validation checks. Its source delta is **+121/−68, net +53 Flags lines**; no concision claim follows. [The preceding source/event study](../README.md) owns the source conditions and interpretation argument. Native comparisons below are finite execution evidence.

The complete Main closure is **146 modules, 34,362 physical / 30,795 nonblank lines, 343 direct imports, 2,834 compiler input bindings and 148 linked AOT objects**. `main.json.gz` records actual sources, four available Lean facets, compiler setup bindings, generated C, AOT/link inputs and SDK identities. Project sources were compared with the frozen Git source and Cli with its pinned revision. The same module roster in the parent has 34,309 physical lines. `bindings.py BUILD_ROOT --repository REPOSITORY` reproduces this audit from a completed normal build; source/cost fields are derived from Git, not inherited comparator constants.

The native SHA256 is **f359b786abbd4dc6e65a0736dc4db3130d62f6952660248f4549579b22499543** (161,696,760 bytes). Production-suite independently archived and decompression-verified it at `~/.cache/patchelf-research/verified-native/<native-SHA>/patchelf.zst`, compressed SHA256 **bf2275ac2c07ba3665ada9ea17e9e6410c0f15f4fc44f177de57ab6c56fab9c8** (38,581,827 bytes).

## Matched native results

`native-controls.json` records 13 cases on each of selected d90c3369… and candidate f359b786…, with private physically distinct outputs and unchanged original-source hashes. The OS-specific records are synthetic registered payload owners placed on the actual pinned Conda libzstd source; they are not claimed deployed customer records.

| Source / action | Selected | Candidate |
| --- | --- | --- |
| one-byte owner at 40 | refuses, preserves sentinel | publishes a2623160… (1,103,584 bytes), retains payload byte |
| owner at 43 | publishes a4c11e9a… | identical whole file |
| owner at 96 | publishes 57775b56… | identical whole file |
| owner interval [40,97) | refuses, preserves sentinel | same diagnostic and untouched sentinel |
| stock libzstd, GNU plain, adaptive, tight VERSYM | success | exact previous whole bytes |
| no-clobber / default-mode controls | refusal | same refusal and untouched sentinel |

The required GNU repository case 75 uses a different source: its byte 40 is not the real libzstd fixture byte. Test-only child **ad010534d8984b7a0ae42feadc1ec34f84ccaecd** passed independently; its retained-byte/version/getpid/dlopen checks are separate from the synthetic libzstd owner above.

Actual private late-publication failures were traced with `strace`, sharing the preceding study's harness and frozen expectations:

- EFBIG on the already successful offset-43 source: both binaries open the destination once, write 8,192 bytes, then fail with EFBIG. Neither result is described as atomic publication or preservation of the previous destination.
- Existing directory on offset 40: selected refuses before publication; candidate attempts one failed open and reports EISDIR.
- Failing chmod shim on offset 40: candidate writes the complete a2623160… file and invokes chmod once, then propagates the shim failure. Selected refuses before either effect.

For refused ordinary payload checks the original sentinel hash, mode, mtime and inode remain unchanged. Fresh-output modes are compared under controlled umask 002. Raw scoped syscall traces and exact errors are retained. `controls-original.py` preserves the inherited harness; `controls-native.patch` records the adaptation to actual binaries and destination snapshots.

## Independent regressions and scope

Suite receipt **b7ec043b7977bc9ab9982b89d2c5ab02cd9cc2c7**, at `ordinary/coverage/product-suite/shared-prep-6873e3f0`, records 163 named cases (local 88/0/1, upstream 65/0/9), properties 25/0/6 and 42 installed inputs (41 byte-identical prior successes, one retained refusal). Earlier cache, foreign-machine and literal/counted controls remained unchanged. Four live relocated/preloaded package contexts used this native's actual a2623160… output and retained workload/version results. Root independently checked case 75 and eight package processes on that output. These are bounded package observations, not universal loader equivalence.

The separate generic publication proof and its warning/error scope belong to the independent reviewer. This packet does not turn native replay into a source-qualified theorem or claim unsupported profiles.

## Portable replay

From this directory in a clean repository extraction:

```sh
python3 replay.py --native /absolute/f359-native --selected /absolute/d90-native --installed /absolute/pinned/libzstd.so.1.5.7 --report /absolute/result.json
```

Requires Python 3, Linux strace and ordinary shell tools; it does not compile Lean or require qemu. It checks both executable hashes and the pinned source hash, shares the existing source mutation functions and expected source/event facts, and uses the existing GNU fixture rather than duplicating a seed. All generated files are private and self-removing. `portable.json` and `portable.log` record the completed clean replay of all 26 commands. Filesystem inode/timestamp values and timing are run-specific; within-run preservation assertions and semantic/event expectations are enforced.

## Build custody

The by-value temporary build `/tmp/patchelf-publisher-native-20261122` is retained under an explicit root lease for one forthcoming Flags/Main incremental successor. It is the sole authenticated AOT prefix; no duplicate store was created. All native consumers released their copies; the independent publication reviewer holds a temporary import-only loan until its explicit release. The frozen ledger and executable archive preserve the 6873 baseline before any successor mutation. Final reclamation requires last-borrower release and the project-scoped incoming-link/process guard; retention is not reported as recovered disk space.

Later lifecycle: the specifically leased prefix was reused once for 3785, then all borrowers released and the entire owned build was retired. See [final cleanup](../native-3785b44c4/cleanup.json); the original frozen receipt above and permanent executable archive remain intact.
