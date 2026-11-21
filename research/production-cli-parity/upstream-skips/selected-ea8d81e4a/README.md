# Applicable upstream skip audit on selected ea8d81e4a

The selected product is `c92c8d1436b2352795c68f6a4abe5803fe658df2`, native SHA-256
`c08a20f024939600f0176b6515faeb9d8196accbcf79f8bd39c83c9d47082d5c`.
Its historical official result remains **65 passed, 0 failed, 9 skipped**.
This audit neither reruns the whole suite nor rewrites that result. It uses the
same archived native, not a rebuild. Every audited script matches both pinned
upstream `2b4b49d36b62690860414dd127f567be4f1f3208` and the suite's recorded hash.

| Script | Actual reason for historical skip | Current independent check |
|---|---|---|
| executable-header-rewrite | x86_64 Linux guard on AArch64 host | Unchanged script still exits 77 before fixtures |
| executable-page-growth | Same architecture guard | Same 77; its exact one-page downward LOAD movement is also a layout assertion |
| header-load-pht-growth | Same architecture guard | Same 77; full PHT coverage after repeated edits remains an unexecuted exact test here |
| strip-gap-rewrite | Same architecture guard | Same 77; strip followed by further growth is a distinct interaction |
| short-first-segment | Literal `amd64` Linux guard, prebuilt x86 file | Same 77; gzip exists. Do not equate this spelling with the other scripts' `x86_64` guard |
| large-page-dynamic | Built fixture is ELF64; test requires non-ARM ELF32 ET_EXEC | No archived applicable `large-page` fixture located; ordinary MIPS main is not a substitute for the oversized-page input |
| set-rpath-rel-map | AArch64 main has no MIPS relative debugger tag | Genuine saved MIPS main exists, but exact script also needs MIPS-capable objcopy and direct `./main` execution. Host BFD lacks MIPS and there is no registered MIPS binfmt handler |
| remove-rld-map-rel | Same fixture/tag mismatch | **Exact unchanged upstream script now PASS** on saved genuine MIPS main; no execution or cross tool required |
| verdef-relocate | No available linker/writer layout moves `.gnu.version_d` | Fresh unmodified script returns 77 on both selected native and upstream reference: default/bfd/gold do not move it; lld/mold unavailable |

These are script guard/layout exits, not configured harness exclusions. The
recorded runner executes the selected script and records its actual status;
it has no forced-skip branch for these cases. Missing optional linkers help
explain the verdef layout limit, but neither that skip nor architecture
inapplicability establishes a semantic implementation failure. The additional
local `version-section-references` skip likewise reports that the linker
layout did not relocate definitions; it is not counted among the nine official
scripts. No unavailable tool was installed or downloaded.

## Exact newly applicable upstream case

Recover `main` from Git `471decca` at
`research/production-cli-parity/foreign-official-mips-pages/version-filename-origin/source.gz`.
Its decoded SHA-256 is `bb7ea45aaaaead8a69531f520a0d2dec7ba3cb039af94a4405ed8de2a1b72e3e`.
The 71,420-byte ELF is a genuine MIPS32 little-endian ET_EXEC with `.rld_map`,
`DT_MIPS_RLD_MAP_REL`, two dependencies, and RPATH `/nonexistent`.

With `src/patchelf`, `tests/main`, and the exact upstream
`tests/remove-rld-map-rel.sh` in a fresh directory, run from `tests`:

```
sh -ex ./remove-rld-map-rel.sh
```

The original and both edited files satisfy
`dynamicVA + ordinal * 8 + relativeValue = rldMapVA`, with zero residual in
all three observations. Removing `libfoo.so` removes one dependency; removing
RPATH removes its tag. Both move the debugger tag from ordinal 15 to 14 and
adjust its value `0x1fd7c` to `0x1fd84`, preserving target `0x420010`.
`main` is unchanged. Root independently recovered all three inputs, reran the
unchanged script, checked the requested effects and reproduced the equations.
This is a source-applicable exact upstream test, not a native MIPS loader run
or a claim about other mapped consumers. No revised whole-suite total is
asserted from this one changed fixture assignment. Exact hashes and logs are
in [results.json](results.json) and [run.stderr](run.stderr).

`replay.py REPO NATIVE` repeats this one exact case with temporary files and
validates all three input/script/native hashes. It requires Git, Python,
POSIX shell and GNU readelf, no SDK or guest. The native may be decoded from
the existing SHA-addressed zstd archive; the replay does not build it.

## Next source-level interaction

The most directly unexercised ordinary operation outside SET is
**`--add-needed` on a large-page ELF32 executable when DYNAMIC must move**.
The exact upstream `large-page-dynamic` test was never reached by the ELF64
fixture. Package correctness depends on the actual LOAD mapping being writable
when the loader stores `DT_DEBUG`, together with retained original relative
consumers such as MIPS debugger pointers where present. An applicable saved
ELF32 non-ARM oversized-page package plus an original-source useful relocation
condition would advance this gap. An ordinary MIPS main, permission checks on
PT_DYNAMIC alone, or a new target-success assumption would not discharge it.
This audit establishes missing applicability/coverage, not a new failing CLI.

The separate moved-VERDEF obligation remains: demonstrate a real original
whose actual version-definition chain moves and retain its elected runtime
root, auxiliaries and callable export meanings across interpreter/growth and
strip interactions. Both successful no-move executables and the current
conditional 77 oracle leave that event untested. A source condition must
predict the supported construction, rather than assuming future relocation
or check success. Existing bounded version proofs and separate guest controls
are not relabeled as this exact skipped test.

All disposable binaries, generated link probes, scratch outputs and the
owned temporary pointer were removed after sealing this receipt. Only these
small logs, source replay and hashes remain; Git/verified-native recovery
inputs were unchanged.
