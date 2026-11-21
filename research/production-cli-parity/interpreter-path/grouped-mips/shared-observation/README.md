# Sharing interpreter observations on b53bb498

This comparison subtracts eight physical lines from the 107-module production Main and three more from the source proof of unchanged interpreter publication. The baseline and trial use the same original request and the same three independently elected interpretations. The named section must contain the **entire counted operand plus its terminator**. The nominal kernel path and each supported mapped interpreter must designate the requested visible first-NUL spelling. The emitted file must retain the supported original page sizes.

| Project sources, counting shared imports once | Baseline physical | Trial physical | Baseline nonblank | Trial nonblank |
| --- | ---: | ---: | ---: | ---: |
| Main, 107 modules | 31,831 | 31,823 | 28,576 | 28,567 |
| Original.unchanged alone, 9 modules | 2,771 | 2,788 | 2,459 | 2,474 |
| Main and Original.unchanged, 108 modules | 31,890 | 31,879 | 28,632 | 28,620 |

The smaller Main has six optional-interpreter dispatches reduced to one implementation. It reuses the singleton interpreter-program ordinal from retargeting in the mapped-payload check. It also shares the independently retained program loop between fixed and growing writers. The two projections preserve distinct bounds and diagnostics. The fitting writer checks unchanged sections and reads programs at original offsets. The growing writer uses each corresponding output program's new offset. Moving the shared loop into ClassView increases the source cone of the standalone unchanged-publication proof.

The counted-name check compares two ByteSlices directly. Taking the smaller of the requested end and named section end implements the existing size requirement even when the file itself is truncated. Existing StoredNeeded string lookup now uses the general slice-to-extract equation too. A rejected intermediate implementation copied the clipped bytes into a ByteArray. For 512 rejected requests over a 2 MiB shared file with a 3 MiB operand, the old guarded comparison took 1 ms, the copying variant 4,142 ms and ByteSlice 3 ms in one interpreted run. These timings measure repeat refusal only.

## Evidence and boundary

* Comparison.lean (96 lines, charged separately) proves all-input exact Except results for the whole counted interpreter publication check, optional staging including failing view election, and both retained-payload projections. It also proves the re-elected ordinal equals the original singleton ordinal. Both Comparison and the migrated existing Original.unchanged theorem passed leanchecker. The old observation definitions copied into the audit file remain outside the production/public-proof counts.
* The candidate recompiled all 52 affected b53 modules through Flags plus Main from bound source/facets. The two proof roots also compiled with warnings as errors. The 24 ordinary calls compare the frozen b53 native to the candidate's actual interpreted runFlags. Thirteen succeed and eleven refuse. Both invocations agree on status, stdout, stderr, file digest and permissions; both leave the sentinel intact on refusal. Raw counted tails, both flag orders, printed output, relocation to adjacent or watched bytes, differing physical origins and the empty operand are included. The b53 empty-note regression remains in these results.
* The source-only public theorem here covers original identity. Growing and grouped success are exercised in the finite command comparison. Full ordinary equivalence, a general changed-source success proof, a newly linked candidate native, and a full upstream suite are outside the evidence of this comparison.
* The grouped writer's demand for a shared physical span and an exact payload length is a placement policy. The final publication predicate accepts equivalent names at distinct origins and can admit additional bytes beyond the counted name. Substituting that predicate for grouped placement would broaden the baseline domain. Dropping the mapped observation or stopping at the first NUL of the counted section would lose independently observable data.

## Replay

Use the research repository with the pinned commits, the b53 Lean project and its pinned Cli dependency with their built library facets, Lean 4.29.1, a C compiler, and the frozen b53 executable. From this directory run

```sh
python3 replay.py "$RESEARCH_REPO" "$B53_LEAN_PROJECT" "$CLI_PACKAGE" "$LEAN_SDK" "$B53_NATIVE"
```

The replay checks 106 original source digests and all four library facets, applies product.patch to exact Git sources in a temporary directory, and compiles the affected source reverse through Main. It applies original-proof.patch to the proof from 155483079. It then checks the kernels, rebuilds the VM's POSIX shim including the generated operand-file wrapper, regenerates the MIPS inputs, runs both sides, and asserts the stored results. The optional VERIFIED_SELECTED=1 consumes the exact selected library recorded in selected.json.gz instead of rebuilding the reverse. That route has been replayed from a fresh temporary directory. The baseline route requires the exact original library recorded in parents.json.gz. A first smoke harness lacked the boxed operand-file FFI entry; results include only the corrected harness.

The evidence records b53bb4989a920db21c82aa36e4d485f95e8e8f63. The seven changed sources and two transitive cone comparisons are itemized in costs.json. The unchanged-source proof originally came from 155483079fddd3fa8c21e1f4bc76bd1518a0b73e.
