# Conda libzstd: ordinary append corrupts BSS; guards prevent publication

Source: installed `handheld/lib/libzstd.so.1.5.7`, SHA256
`e7808cb1d5adf241cb251ac0cb0f3b4497f404880aca38338126d740e64d567f`.
Exact request: `--force-rpath --set-rpath '$ORIGIN/../lib' --output DEST SOURCE`.
The operand is **14 bytes**, not 13 (an initial progress message misstated this).
Source RPATH is `$ORIGIN/`. Original-only `exclusiveSlotAt?` returns
`some ((14774,14782),none)`: an 8-byte slot, insufficient for this operand.
This is not the admitted fitting branch established for Bash.

Product is exact 027bebb8545be85dd5e7c0b4a9b3732ae0ca28e6, native
`24c5d45c323c4708c37ae4f0d29211352d25c00e5406c436d95a7b0a8ee3e768`.
Pinned C++ binary is `48efde6a0b19fe6d6f371f770f2a67323b5c656fdb0cc93ea1217b3903ab4261`.
No product changes, new editor build or proof admission are part of this report.

## Actual normal route

The exact-instruction AArch64 GDB trace has 58 entry/return events. It uses the
previous ingress tracer with additional stored/shortened fallback breakpoints.
`replaceMultiplePathsBytes` succeeds, returning a 1,130,984-byte candidate,
SHA256 `ac7c118d5304fd0c75f09278bd4f37536dac7d5eddcf027e85a0f5cdd6b49085`.
The first `chooseSet` finishes that candidate, but its actual `MappedPathSet.check`
fails **initial object data changed**. Stored and shortened alternatives then fail.
`storedMode?` returns none. `ordinaryPathBody true` constructs the same candidate;
its following occurrence check rejects the same object change. Subsequent fallback
attempts fail again. Neither `publishPathOrNeeded` nor `publishFlagFile` is reached.
The command exits 1; a pre-existing 0640, mtime=1000000000-second sentinel is intact.
The last diagnostic, `short spelling requires bounded supported consumers`, is a
fallback diagnostic, not the first rejection or the cause of this candidate's loss.

## Exact consumer and layout

The original final RW LOAD has offset 0xff030, VA 0x10f030, filesz 0x1038,
memsz 0x1068. Its last 0x30 bytes are BSS. The candidate extends filesz and memsz
both to 0x14af4 while keeping this LOAD's start/displacement. It puts .dynstr at
file 0x110000 / VA 0x120000. The old .bss is still declared NOBITS at VA0x110068;
nonallocated .comment occupies the same *file* offset0x100068. The expanded LOAD
now exposes .comment through the two exported runtime STT_OBJECT declarations:

| Symbol | VA | Original bytes | Candidate bytes | Native value |
|---|---:|---|---|---:|
| g_debuglevel | 0x11006c | zero fill | 20 28 63 6f | 1868769312 |
| g_ZSTD_threading_useless_symbol | 0x110070 | zero fill | 6e 64 61 2d | 761357422 |

Both declared values are zero in the source and C++ target. Fresh ctypes loads in
both RTLD_LAZY and RTLD_NOW observe the candidate changes. All six calls still
return ZSTD_versionNumber=10507: merely loading/calling the version function
would miss the retained-data failure. The actual runtime object observer catches
it in all five registered mapping worlds (4/8/16/32/64KiB), both acquired roles.
The candidate retains all linked object entries and declared object readings;
its differing readings are those two independently selected runtime symbols.

Separate exact native breakpoints (`layout-trace.gdb` / `.log`) observe three
`growEOFWith` calls with `loadGrowth=Option.none` and three `extendLoadAt` entries.
The source site explaining the unsafe extension is `growEOFWith`: with
`loadGrowth=none`, `reuse` is just `canExtendLastPtLoad`; that predicate checks
rounded file/VA geometry, not filesz=memsz. `extendLoadAt` then replaces the two
extents through the append. Its masked-growth alternative already has a
filesz=memsz restriction. This identifies a realization decision to investigate;
it is not a proof that every extension with BSS is impossible (materializing
compatible zeros or choosing a separate mapping could retain the observation).

## C++ comparison and exact observer scope

C++ exits0, output SHA256
`80cf262278ad6c1a45643f94dbfab7e63867eca19cb8c2fced5e618590870bf1`, size1,137,577.
It keeps the old RW LOAD and adds one LOAD (7 total), so BSS values remain zero.
Both outputs pass actual `validateBytes`, requested normalized path/name meaning,
retained dynamic policy and runtime relocation checks. Both retain complete
version demands. The candidate also retains actual import readings.

C++ does **not** satisfy the whole existing 027b checker: `initialObjects` retains
nominal symbol-table section identity24, while C++ moves that table to22. Removing
only table identities in this diagnostic projection makes all object readings equal.
Its version/import check also rejects 363 of400 used-symbol occurrences per role:
all these differences disappear on masking just the retained symbol record's two
st_shndx bytes (6..8); selected import bindings/names/info/visibility/high bits agree.
The sampled actual cells change shndx11 to9. Thus C++ provides a real BSS-preserving
layout, but cannot be substituted wholesale while claiming the stronger current
raw-cell/table-identity observations. The useful next realization is one preserving
BSS **and** these explicitly retained source identities/cells, such as the existing
pool-only mover being evaluated independently by ordered_imports. No broadening
of canonical fitting applicability or removal of the object guard is justified.

## Replay and evidence

`replay.py` accepts authenticated native/C++ binaries, the exact original, Lean4.29.1
and an authenticated 027b normal prefix. It uses a self-cleaning temporary directory,
physically distinct outputs, source hash checks, actual lower writer/readers, native
loads and optional exact-instruction GDB tracing. It needs no network or compilation
of the editor. `Probe.lean` is only a diagnostic consumer, not a new writer/qualifier.
`donor-check.json` rehashes all159 borrowed module facets, all direct roster edges,
and all project sources against Git027b, with no mismatches; the donor ledger is
hashed in that file. The owner retains custody of its prefix; this lane releases it
after final replay. `results.json.gz` is the fresh full replay (including trace and
native calls); `events-initial.json.gz` preserves the preceding trace separately.
The installed input is not redistributed. This is finite failure/retention evidence,
not a new source-success theorem, official-suite verdict or product selection.

Example (all arguments are supplied recovery locations):

```sh
python3 replay.py --source /path/to/verified/libzstd.so.1.5.7 \
  --native /path/to/027b-patchelf --upstream /path/to/reference-patchelf \
  --lean /path/to/lean-4.29.1/bin/lean --prefix /path/to/027b/lib \
  --output /path/to/results.json --gdb
gdb -q -batch -x layout-trace.gdb --args /path/to/027b-patchelf \
  --force-rpath --set-rpath '$ORIGIN/../lib' \
  --output /path/to/distinct-destination /path/to/verified/libzstd.so.1.5.7
```

The second command is an optional narrower native source-branch discriminator;
it produces no output on this source. The pinned input is architecture-specific
AArch64; native value controls here run on AArch64, not through a generic loader
model. The replay has no official-suite count implication.
