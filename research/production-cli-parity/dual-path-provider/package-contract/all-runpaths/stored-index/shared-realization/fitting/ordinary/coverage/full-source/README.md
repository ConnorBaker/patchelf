# Joined ordinary forced RPATH on installed files

Each input is an unmodified installed original with a changed, fitting path. The earlier canonical fitting, ingress and retained-observation qualifiers accepted these ten of twenty native fitting cases in the 42-file Nix/Conda inventory. The literal request is `$ORIGIN/../lib`. The recorded upstream 2b4b49d3 and Lean 027b normal executables both published the same complete file for each of the ten. The prior corpus receipt also records the reopened RPATH and ordered nonpath references for each result. [Native comparison](../README.md)

**The joined public computation certified and wrote 8 of the 10 files.** The seven Nix successes were Bash, libseccomp, libsqlite3, libboost_url, libaws-c-auth, libaws-crt-cpp and libaws-c-common. Conda libtcl8.6 also succeeded with an original RPATH. Every published byte matched both previous normal executables, and all ten originals retained their SHA-256. The two certificate refusals preserved their destination sentinels. All ten passed original payload, exporter/ownership, retained observations, file facts and standalone original validation. Each had zero nonzero file holes. The joined result on this request covers eight of the twenty fitting edits across the inventory. The other ten fittings failed earlier source qualifications. The remaining 22 originals represent identity, growth or insertion cases outside this comparison.

Each timed call includes Lean startup and the joined qualifier. Successful calls also execute flagFile, write the destination and compare it. Observed times ranged from 1.750 to 212.449 seconds (median 12.053). libaws-crt-cpp took 212.449 seconds. The measurements were taken on a shared host during other proof runs. [Individual timings](elapsed-seconds.json)

The decisive validity restriction is in `OriginalComparison.ModeImage.canonicalResources`. Its coverage test exempts NOBITS, but its later `others` test asks for a licensed file interval for every section other than DYNAMIC and the string table. The two offending section headers describe memory-only SHT_NOBITS. Both declared intervals extend beyond file end and intersect zero planned writes. The message `unrelated original section changed` thus does not demonstrate an actual write to either section. [Exact per-section decisions](section-frame.tsv)

| Original | Section ordinal | File offset | Section size | File size | Overlapping writes |
|---|---:|---:|---:|---:|---:|
| libgc.so.1.5.6 | 32 | 263136 | 1131088 | 541288 | 0 |
| libmimalloc.so.3.5 | 24 | 264136 | 54776 | 302944 | 0 |

`Stages.lean` calls original payload, fitting ownership, retained and validity selectors, and ordinary file facts independently. Its TSV fields are original path, payload, ownership, retained, validity, file facts, nonzero hole count, supported and bounded cleanup flags, and standalone `validateBytes` on the **original**. Only the first reached rejection of `fromBytes` decides qualification. [Stage observations](stages.tsv)

The unchanged `VerifyCommand` runs `PackageRpath.Ordinary.fromBytes` on the original first. On success it calls the actual `flagFile` with the matching FORCE/SET arguments and compares the published file to the returned bytes. This tests the file command beneath argv parsing. Qualifier failure returns before `flagFile`. Each attempt resets a separate destination to a sentinel, hashes the original before and after, and compares each published output against both native hashes. [Per-file SHA-256 and diagnostics](cases.json)

## Reproduction

From the ordinary fitting research directory, with these exact files installed, reuse an authenticated Lean 4.29.1 command prefix:

```sh
python3 coverage/full-source/run.py --sdk "$SDK_BIN" --upper "$RESEARCH_LIB" \
  --lower "$PRODUCT_LIB" --output "$RESULT_DIR"
```

The script checks the 259 reached source and interface hashes and all 555 direct project edges against the command source roster and final replay receipt. The author's corpus run reused the strict command build. This closure has 44,072 physical source lines. The entire two-root command proof graph is counted in the command receipt. [Verified command and sources](../../command/README.md)

To run coverage during a fresh command replay, use `python3 command/replay.py --sdk "$SDK_BIN" --coverage "$RESULT_DIR"` from the same directory. This shares the single compiled graph until the coverage controls return. The frozen command receipt SHA-256 is `b8ac381d6f72837b672618c330c144b863068c7b46ea17e8ab59a93ae198b365`.
