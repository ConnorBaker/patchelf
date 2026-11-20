# Production frontier after bounded RUNPATH insertion

Source review and six independent native controls, 2026-11-20. This is a traced
frontier, not a replacement plan or a new acceptance baseline. The controlling
plan remains `research/current-plan.json`.

Production source: `3b5f6f9a8e90e8e9bf6d3dba2d345f8d0210ab2f`;
source inspected at `8a98b8297f66034e4aa4bb7c463434ed7d05bfa4` has unchanged
CLI, flags, path replacement and NeededReplacement files. C++ authority is
pinned upstream `2b4b49d36b62690860414dd127f567be4f1f3208`, not a newly
queried mutable master. `src/patchelf.cc` blob is
`1e55df093aa8b289fe3c44417b3ac141547105be`. Captured executable hashes and
literal requests are in [results.json](results.json).

## Command meaning and theorem boundary

| Family | Actual production computation | Existing research result and remaining work |
| --- | --- | --- |
| Set an absent RUNPATH | Public class writer and native typed fallback; fixed public flag ordering | `path-insertion/validation/typed` proves bounded nonempty absent-path insertion through the actual class writer/parser/validator and literal CLI dispatch. This is not replacement, shrink or general ELF success. |
| Choose stored versus fresh text | Production has its existing string-pool policies | `runtime-runpath-choice` proves actual nine-tag runtime string-reader effects for pathless insertion with stored-or-fresh source-only admission. Its common reader omits symbol/version consumers and old-byte cleanup; production still has its narrower four-tag reader. |
| `--shrink-rpath` | `CLI.lean:498–555` splits colon components, retains relative components, probes unresolved ordered NEEDED names, checks raw machine spelling, handles prefix restrictions, then replaces path text. `CLI/Flags.lean:137` composes this with cache invalidation and row selection. | No source-useful theorem for this filesystem-dependent command follows from a row-removal theorem. The request needs a library-probe world and retained string owners, as well as ELF observations. The shrink owner is tracing this correspondence. |
| `--remove-rpath` | Removes path rows and invalidates cache; leaves old path text. | `runtime-removal` proves a separate bounded sole-trailing-path removal by writing DT_NULL. It neither shrinks colon text nor supplies arbitrary removal/cleanup/Boundary success. |
| NEEDED replacement | `Elf/NeededReplacement.lean:18–93` applies a simultaneous map, supports suffix offsets and same-run allocation reuse, traverses version filenames, and reports cache invalidation. | Historical bounded UsefulNeeded and current actual runtime string readers must not be conflated with a theorem about this production planner and all actual symbol/version/loader consumers. In particular, upstream replacement does **not** generally scrub old NEEDED names (`patchelf.cc:2000` onward). |
| Obsolete path references | `exclusivePathAt?` validates a finite set of live owners before in-place X-tainting; fallback retains the source occurrence. | This has a concrete ordinary packaging gap below. Source-derived owner permission and designated obsolete-only dependency cleanup are a higher-priority stronger-caller requirement than another isolated lookup lemma. |

In pinned C++, shrink computes a colon string (`patchelf.cc:1725–1770`) and
then follows replacement (`1870–1940`). Shrinking a present path to empty
**keeps an empty RUNPATH row**. Removal returns before replacement-only
scrubbing. Deleting an ELF extent or a DT_NULL row does not model this command.

## Independent ordinary version-script packaging counterexample

The immutable captured source is a normally linked AArch64 ELF64 little-endian
shared library, not a hand-mutated alias fixture. GNU ld emits version nodes
`source.so` and `V1`; `exported@@V1` returns 42. Its only path is
`/nix/store/00000000000000000000000000000000-obsolete-only/lib`.
There is no DT_NEEDED and no input dependency under that nonexistent path.
Input SHA256 is
`50e63f791262ba4e0f83ec36341f1853c32246096a32144d8e7db6d12f698a43`.
The input hash is unchanged after all six calls.

| Request | Official output | Production3b output | Actual native observation |
| --- | --- | --- | --- |
| `--set-rpath /other` | RUNPATH `/other`; old store literal/hash absent | Same RUNPATH; old store literal and its 32-byte Nix hash fragment retained | Both dlopen and return 42 |
| `--shrink-rpath` | Present empty RUNPATH; old store literal/hash absent | Present empty RUNPATH; old store literal/hash retained | Both dlopen and return 42 |
| `--remove-rpath` | No path row; old store literal/hash retained | Byte-identical output | Both dlopen and return 42 |

The store path is deliberately fake. The reference check scans whole output
bytes for the literal `/nix/store/<32-character Nix hash>-<name>` and, separately,
the exact 32-byte hash fragment used by Nix reference scanning. It does not add
outputs to the Nix store or assert global derivation/closure equivalence.

[Source consumers](source-consumers.json) independently decode the source's
physical DYNAMIC string references, every linked DYNSYM name and every GNU
VERDEF auxiliary name. The sole reference into the old occurrence (pool bytes
107 through its first NUL at168) is RUNPATH107. Version names94/104 and all
symbol names are outside it. Runtime DT_VERDEF0x3b0 and count2 agree with the
named section0x3b0, link4 to the actual .dynstr. Readelf independently reports
the same sections, dynamic entries, symbols and version names.

The actual failure path is narrow: `Elf/ClassPathSlot.lean:46` declines version
observers; `Elf/Ops/ReplacePath.lean:34–124` conservatively excludes VERDEF
both through its raw-tag allowlist and its supported linked-section consumers.
The allocating replacement fallback therefore retains the old occurrence;
its path effect and native load can still succeed. This is a cleanup parity
failure on a normal source, not a loader failure or an invented alias conflict.

The minimal candidate repair is actual VERDEF owner interpretation with
runtime/section/count/pool agreement and complete auxiliary-chain/string
support. Nonaliases can permit cleanup; real whole/suffix aliases must retain
their meaning. Malformed chains, mismatched runtime primary, count disagreement
and unknown consumers require conservative fallback or justified rejection.
The production scrub owner owns implementation and adversarial controls;
this record changes no runtime or tests. A fix is not accepted by this record.

## Replay

Run from a clean extraction with explicit executable inputs:

```sh
python3 replay.py --official /path/to/pinned-upstream-patchelf --lean /path/to/production3b-patchelf --out /fresh/output/directory --cc /path/to/cc
```

`readelf` must be on PATH; the host must load the compiler's native ELF.
The replay records exact executable/input/output hashes, command arrays,
readelf data, byte-reference findings and native results. A different compiler
can change the input hash; the frozen captured receipt is not silently replaced.
Existing whole-suite acceptance is separate and was not rerun for this audit.
