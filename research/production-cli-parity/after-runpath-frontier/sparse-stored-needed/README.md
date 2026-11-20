# Sparse emission for source-qualified NEEDED replacement

A finite list of word assignments denotes, for each original byte, the first assignment covering that byte, or its original value. The earlier writer evaluated that equation independently at every input-file byte. The sparse writer applies clipped `ByteArray.copySlice` operations in reverse assignment order. `emit_eq_reference` proves exact byte equality for **all** sources and assignments, including conflicts, out-of-bounds coordinates, partial overlap and extension past EOF. The original semantic function is retained as `reference`. The unchanged public source-qualified caller now computes the sparse result directly. [Implementation and proof](NeededWords.lean), [public contract and controls](../useful-stored-needed/README.md).

Phase measurements on the two installed-source swaps separated source structure reads, stored-index selection, source permission checks and actual output construction. On the 7,845,048-byte `python3.12`, the earlier emission took 13.454 s and source permission checks took 0.00067 s. Sparse emission took 0.000025 s in the separate measured run. The three other phases then took 0.0113 s, 0.112 s and 0.00068 s respectively. These instrumented runs invoke the original source's private assignment function, write the result to a file, and verify the output SHA against the frozen public fixture. [Phase probe](phases.py), [pointwise result](phases-pointwise.json), [sparse result](phases-sparse.json).

| Installed input | Pointwise useful public CLI | Sparse useful public CLI | Prior readback-only public CLI, paired with sparse | Requested words |
| --- | ---: | ---: | ---: | ---: |
| apt | 0.66 s | 0.25 s | 0.29 s | 12 words / 72 bytes |
| python3.12 | 16.67 s | 0.32 s | 0.30 s | 9 words / 56 bytes |

These wall times include launching Lean, file IO and public interpretation. They are individual measurements. All three callers produced identical per-file hashes. The large-input sparse public CLI still peaked at 572,820 KiB in this run, compared with 502,440 KiB for the paired earlier readback-only caller. The structural reader still allocates a file-size metadata buffer, and the whole-pool support restriction still refuses a previously admitted case. The scope, candidate election, source predicate, error behavior and retained-name theorem carry over from the pointwise useful caller. Eight original cases, enlarged-pool refusal and malformed auxiliary overlap were replayed. [Original measurements](../useful-stored-needed/profile.json), [paired sparse public measurements](public-profile.json), [complete control replay](controls.json.gz).

Only `NeededWords` changes among the ten public CLI modules. Reusing Lean core’s indexed array equations brings the sparse closure to 2,408 physical / 2,132 nonblank lines, up 42 / 36 from the pointwise writer and down 20 / 19 from the first sparse proof. The complete emitter module produces identical C. These counts concern the research CLI. [Cold build and audits](build.json), [law, alternatives and controls](array-laws/README.md).

### Replay

The build stages the checked-in sibling baseline sources, substitutes the single proved emitter and cold-builds the complete source graph. Use Lean 4.29.1 and a repository carrying the pinned production Git object. The baseline fixture is the directory containing the original receipt and provider DSOs. Each build directory must be fresh.

```sh
python3 build.py --lean "$SDK/bin/lean" --repo "$REPO" --out "$WORK/sparse"
python3 ../useful-stored-needed/replay.py --lean "$SDK/bin/lean" --imports "$WORK/sparse/imports" --fixture "$FIXTURE" --out "$WORK/cases"
python3 ../useful-stored-needed/profile.py --lean "$SDK/bin/lean" --imports "$WORK/sparse/imports" --out "$WORK/profile" /usr/bin/apt /usr/bin/python3.12
python3 phases.py --lean "$SDK/bin/lean" --imports "$WORK/sparse/imports" --out "$WORK/phases" /usr/bin/apt /usr/bin/python3.12
```

For the pointwise phase comparison, repeat the final command with imports from the sibling baseline build. Source hashes in the recorded profile identify the installed inputs.
