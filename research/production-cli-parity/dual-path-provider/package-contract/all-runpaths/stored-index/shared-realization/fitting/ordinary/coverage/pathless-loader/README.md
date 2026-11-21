# Pathless Nix interpreter: distinguish stored path from bootstrap/package meaning

The 41/42 corpus's remaining refusal is the installed AArch64 Nix glibc2.44-57
`ld-linux-aarch64.so.1`, original SHA256
`564e872167ba513129451a5b2d000fdd001c2db92cb9ddfd213473e2db5cc7e1`.
Exact command is `--force-rpath --set-rpath '$ORIGIN/../lib' --output DEST SOURCE`;
its operand is 14 bytes. Candidate0739ebec9 native SHA256
`01a64f02278ec3c2155dee63905855a9492d723ed3c46222b0312e82835fc399` is reused,
not rebuilt. Pinned C++ reference SHA256 is
`48efde6a0b19fe6d6f371f770f2a67323b5c656fdb0cc93ea1217b3903ab4261`.
The archived installed corpus is29eee0ca9: `../product-suite/corpus.json.gz`.
No production changes or selection are made here. The measured corpus verdict stays
41/42: candidate refuses a metadata operation which C++ publishes. This report
explains why C++ publication is not package-runtime success on that source.

## Decision-changing result

This source is an executable self-bootstrapping interpreter, not merely an ordinary
main/DSO whose DT_NEEDED lookup uses a path. The exact installed glibc's bootstrap
requires its own interpreted DYNAMIC to contain neither RPATH nor RUNPATH.
A shared-table insertion coherent with the original `_DYNAMIC` owner that reaches this same unchanged bootstrap
therefore cannot also preserve its ability to invoke the guest. This is a restriction
of the pinned native consumer/profile, not generic ELF validity or impossibility
of every conceivable rewritten loader. No new generic pathless writer is justified
merely to make this last metadata edit publish.

The candidate already succeeds for the **same request on a real pathless ordinary
main**, and that edited main loads its private provider through this unmodified Nix
interpreter, printing `loader-probe:73`. Setting the path on the main is a meaningful
package search-root request. Merely putting a tag in a header-selected table which
the interpreter does not actually use is a different, insufficient observation.

## Native controls

A tiny AArch64 guest needs the uniquely named `libparcel_loader_probe.so`, whose
function returns73. It and its provider are compiled from the two included C files;
no editor is built. All loads unset LD_LIBRARY_PATH/PRELOAD/AUDIT/DEBUG overrides,
and use `--inhibit-cache`. “Explicit” below supplies only the private provider
folder plus the original loader's matching Nix libc folder.

| Loader/control | Guest has no path, no override | Explicit matching library path |
|---|---|---|
| Original |127, private provider missing |0, prints73 |
| Exact C++ FORCE output458ea241… |SIGSEGV |SIGSEGV |
| Controlled spare row, neutral DT_BIND_NOW |127, private provider missing |0, prints73 |
| Same spare construction, RPATH |127, bootstrap RPATH assertion |same assertion |
| Same spare construction, RUNPATH |127, bootstrap RUNPATH assertion |same assertion |
| Disagreement control, restored old bootstrap table+old pool |127, private provider missing |0, prints73 |

Applying ordinary FORCE SET to the **guest**, using either candidate or C++, lets
the original loader start it and print73 without an explicit library path. These
are actual restarted processes, not only readelf/synthetic loader observations.
Independent real installed Bash and kernel PT_INTERP controls belong to sibling
`../pathless-loader-independent/`; this packet owns the controlled guest and trace.

## Source and controlled layout

Original .dynamic and PT_DYNAMIC are file0x2fe18/VA0x3fe18, aligned8, size416:
26slots,20active non-NULL entries plus terminator. The hidden local ABS `_DYNAMIC`
also names0x3fe18. The original pool is682bytes at file=VA0x848. Thus this is not a
no-spare-row resource failure.

`spare.py` is a **finite experimental delta**, not a new production writer. It uses
one of those spare slots, preserves the original PHT location/count, PT_DYNAMIC
and `_DYNAMIC` coordinates, copies the pool+14-byte request+NUL into the original
zero gap at file=VA0x2df28 (697bytes), extends only the first RX LOAD to cover it,
and updates the pool's SHT coordinates and STRTAB/STRSZ. No BSS is converted to
file backing. File/VA correspondence is identical and the pool stays RX; its
alignment1 declaration is satisfied. The new extent ends0x2e1e1, before the next
LOAD's file start0x2ee50. All three controls have the same placement and row count.
Only the new row kind/value distinguishes neutral24 from path15/29. Neutral boots;
RPATH and RUNPATH reach the exact native assertions. This rules out lack of space,
DYNAMIC rehoming or BSS corruption as explanations of these particular refusals.

Exact installed source provenance is recorded in `source-evidence.json`, obtained
by allowlisted local derivation fields, without network fetch or build. The local
source archive's `elf/rtld.c:545–548` calls the dynamic reader in bootstrap mode;
`sysdeps/aarch64/dl-machine.h:54–58` derives its root from hidden `_DYNAMIC`.
`elf/get-dynamic-info.h:131–135` requires both path tags absent during bootstrap.
The native assertions identify lines133/134 in that same archive.
The [current upstream source](https://raw.githubusercontent.com/bminor/glibc/master/elf/get-dynamic-info.h)
shows the same condition; the **local archive hash**, not floating master, binds
this experiment.

## C++ output and disagreement controls are not ABI realizations

The exact C++ file has SHA256
`458ea241aca78210ba25d02678a63aed42dc102b24f5482a4f5776cfb1194cd5`, matching the
corpus. It moves .dynamic+PT_DYNAMIC to file0x40a68/VA0x50a68, size432, while hidden
ABS `_DYNAMIC` remains0x3fe18 and compiled `_dl_start` still uses that root.
The original .dynamic SHT owner is16 (pool link5); C++'s owner is24 (pool link23).
GDB catches its crash in `_dl_start+1000`, a NULL-pointer dereference before guest
startup. Restoring only the original dynamic bytes changes the failure to ordinary
missing-provider/old-string lookup errors. Mirroring C++'s new rows at the old
root instead reaches the bootstrap RPATH assertion.

Restoring both original old table and old pool makes the file boot while the
header-selected new table still advertises RPATH. This is a **disagreement control**,
not a claimed valid ABI realization: the old bootstrap table is not the retained
SHT/PT_DYNAMIC owner. The [gABI8.3 dynamic-section contract](https://gabi.xinuos.com/elf/08-dynamic.html#dynamic-section)
associates PT_DYNAMIC, .dynamic and its `_DYNAMIC` label, with DT_NULL termination.
A booting split-table file cannot establish that one coherent active table both
contains the requested tag and meets this loader's bootstrap contract. It also
does not cause the private provider to be found without an explicit search path.

## Actual candidate failure, not the last fallback diagnostic

The exact-instruction trace records54entry/return events. The fitting writer returns
an error on this pathless source; stored fallback cannot find the requested path
in an elected pool. `ordinaryPathBody true` then returns bytes:
`d9118ac18714a992c3b3dae62431ff465651d1c7c968e006e926644a1dfe3192`,264448bytes.
The following actual occurrence checker rejects **initial object data changed**.
Later finish/check attempts reject the same object change; no publisher is reached.
The raw intermediate extends the RW LOAD's filesz0x1aa4/memsz0x25b0 to both0x11469,
exposing file metadata through original BSS, as in the separate zstd discriminator.
For example the original zero-filled exported `_r_debug` at VA0x40bf0 now reads
nonzero file bytes at0x30bf0; `__nptl_initial_report_events` at0x40c60 reads0x90.
Its direct guest invocation also SIGSEGVs, independently of the guard.
The final `short spelling requires bounded supported consumers` diagnostic describes
a later fallback, not the first retained-data failure. Existing0640 sentinel and
mtime1000000000seconds remain exact; original SHA is unchanged.

## Existing evidence and scope

The prior canonical fitting source theorem requires an existing elected path/slot,
so it does not admit this absent-path source. Existing pathless insertion evidence
(e.g. `research/dynamic-path-window/insertion/`) covers its declared DSO/table,
version, object and ABI observations; it does not by itself model this interpreter's
native self-bootstrap assertions. The main positive above exercises an existing
normal pathless constructor on a useful package request. No future target-success
premise is introduced as source applicability; no new public useful-source theorem
or whole-suite count is claimed here. The proper next action is to expose/retain
this concrete bootstrap observation in supported-profile reasoning, and improve
diagnostics separately if desired, rather than call41/42 a universal insertion gap.

## Replay

`replay.py` verifies exact original/editor/reference hashes, compiles only the tiny
guest/provider, runs all controls in a self-removing temporary directory, and can
capture the exact native trace/intermediate with `--gdb`. Input copies and outputs
are distinct. Supply `--loader`, `--editor`, `--upstream`, `--libc-directory` and
`--output`; `--cc` defaults to native cc. `results.json.gz` is a fresh complete replay;
initial controls are retained separately. `layout.txt` records program/section rows
and `_DYNAMIC` for all decisive controls. This is AArch64 native evidence and a
source-backed discriminator, not a production implementation/proof of all loaders.
