# SET/ADD path direction: loaded names and competing DYNAMIC views

Frozen production 878 (`bfe91c122a492ef72fbbcab4cf1687ac97d14f28c046ca1a1a9345f0bdefab04`) can successfully print the requested RPATH while changing a live, nonzero symbol's name. On the runtime-live, page-shadow and 64-KiB-congruent aligned-shadow inputs, `--force-rpath --set-rpath` with either the original spelling or `/new` changes the loaded name index from29 (`ion.so.1`) to14 (`l-observed-version.so.1`). The setter removes the leading path row and appends its replacement, exposing SONAME14 at the aliased word. It does not simply change29 to15 at that word. Both files load; the native client independently checks reserved symbol zero, SysV hash count, bounded name and first NUL. This is finite loader evidence, not whole ABI validity.

The independently constructed original RPATH15 source also loads with reserved zero intact. Ordinary `--set-rpath`, same or different text, changes its loaded index15 to14 while correctly printing RUNPATH. Repeating a successful edit retains the changed name; switching the output back to RUNPATH does not restore the source name. Same-spelling `X` and nonzero-empty controls change numeric indices but retain their meanings. NoName stays distinct from nonzero empty.

Ordinary RUNPATH SET/ADD on the tested shadow sources retains29 at the shared word and retains the loaded name. These positives do not establish obsolete-text cleanup safety for a separately elected symbol aliasing the old path characters. No ordinal-two VALUE or additional scrub-only fixture was constructed after the existing mode changes discriminated.

The existing owner-transported alternative followed by the **same normal setter** admits original, stored-SONAME and fresh-text requests, preserves loaded name29 and has byte-identical ordinary repeats. Nonpath tag order, decoded strings and agreement of actual section/runtime rows are retained. DT_STRTAB/STRSZ change, so raw row equality is not claimed. These small DSOs have no NEEDED, VERNEED or VERDEF roles; this is not a full version/relocation preservation result or a source-useful theorem for the combined realization.

The shared sorted four-way sources distinguish physical path presence `p` from loaded presence `m`. All16 root commands reproduce exactly after trimming final newlines. For SET `/new`:

| Source | Lean878 loaded result | Pinned upstream loaded result |
|---|---|---|
| p0m0 | absent | RUNPATH `/new` |
| p0m1 | old RUNPATH | RUNPATH `/new` |
| p1m0 | absent | absent |
| p1m1 | RUNPATH `/new` | RUNPATH `/new` |

Both printers report `/new` in all four successful SET cases. Upstream therefore succeeds under the loaded request in3/4 cases, Lean in1/4. Removal is recorded separately and agrees with the shared removal receipt. The counter distinguishes actual mapped execution from the printer; acceptance alone is not treated as input validity.

## Replay

Run on Linux AArch64 with4-KiB pages. The generator/client and per-page reader are reused from [declared-symbols](../../linked-path-extent-recovery/a2/declared-symbols/README.md), the owner transport from [leading-symbol-alias](../leading-symbol-alias/README.md), and the four-way generator/client from [mapped-paths](../public-symbol-choice/mapped-paths/README.md). Shared dependencies are commits19b8535a and d6424edc; this packet does not fork those generators. GNU as/ld2.42 and cc13.3 reproduce the recorded base SHA `fd989666f9f83459c83cffe0fcfb766d2ac559c7ef810a1798a0d1ea14a1fc3f`. Different toolchains may produce a different fixture: the runner checks rather than silently repins it.

```sh
python3 replay.py \
  --editor /absolute/frozen-878 \
  --upstream /absolute/pinned-upstream \
  --assembler /absolute/as --linker /absolute/ld --cc /absolute/cc \
  --lean /absolute/lean-4.29.1/bin/lean \
  --lean-path /absolute/878-library:/absolute/878-Cli-library \
  --out /absolute/new-replay-directory
python3 check.py /absolute/new-replay-directory/report.json
```

The output directory must not exist. No input is also an output. The script builds only small genuine fixture/client binaries; it performs no native product build. It runs the existing Lean page reader under the supplied source-consistent878 imports. This is **not an independent cold build** or a fresh compiler-import audit. The report pins tool versions/hashes, reused source hashes, exact requests, source/target hashes, actual command exits/stdout/stderr and retained observations. Only relevant explicit parameters are recorded; no environment dump. Known absolute roots are normalized in published evidence.

`report.json.gz` is the clean portable rerun. Its45 primary cases comprise seven sources×six requests plus three owner alternatives (42accepted,3safe validation refusals on page-same). Separate fields record two original RPATH reversals, three owner repeats, sixteen mapped commands and the actual five-world page-reader results. `expected.json` and `check.py` compare all primary/reverse/mapped file digests and normalized root16 command outcomes, rather than merely checking successful exits. All45 source/target digest pairs match the first independent trial. Root16 original receipt SHA is in `expected.json`. Counts deliberately do not conflate the nested repeats with primary requests.

`source-cost.json` charges new runner/checker separately from reused fixture/client/reader/transport support. Zero production declarations or runtime restrictions changed. No full retained relation, generalized native safety, cleanup-only safety or whole parity follows.
