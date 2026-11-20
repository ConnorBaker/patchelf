# Fixed-offset application reads through ordinary path changes

Native product `6e384fd4bc89aa33ae42030670bc9ea61e4dc802` preserves three original application reads that failed on 1b. A fourth runnable executable demonstrates a remaining failure after GNU strip. The executable SHA-256 is `4ff4f6deb95deffe99dd5e3d5cd4e8833e4d472cf24da41bcea1e091230b199c`. [Source, tool and binary identities](summary.json) · [Predecessor application failure](../whole-1b8780bc/README.md)

All 155 original script verdicts match 1b. Upstream had 65 passes and nine skips, including the separate original invalid-ELF script in the inventory. The repository had 79 passes, one failure in the existing class-placement debug diagnostic, and one skip. Revised diagnostic case 60 at test-only `608d6f6d` passed separately on the same binary (script SHA-256 `67b169bd1d03a48f2113e5a0c4081f5612126127f4e54523c4172e1809b94e88`). Seed 20261119 yielded 25 property passes and six skips. Compound, ABI, raw-path and APT companion results also match the predecessor. [Each script and actual reason for each skip](results.json.gz) · [Original and successor comparison](summary.json)

Each of nine originals received a short and a growing request through ordinary SET, explicit debug, forced RPATH and print-plus-SET. The resulting 72 files reopen to the requested path. Each agreed with the original on the ordered program types and complete payload bytes of the NOTE, GNU_PROPERTY and separately enrolled opaque headers. Each published file was run directly, run with a loaded program-header observer, stripped with GNU `strip --strip-debug` into a separate output and run again. The same 72 actions on the 1b executable and the pinned upstream executable supply comparisons. The table gives actual process outcomes for all eight commands per source unless a length is specified. [All 216 command, file, program-header and guest observations](native-controls.json.gz) · [Independent reader](observe.py)

| Original input | 6e output before strip | 6e output after strip | Original after strip |
| --- | --- | --- | --- |
| Two programs reading at 3,612 and 34,178 | Each finds the original bytes and exits 0 | Each reports the missing marker and exits 3 | 3 |
| Independently compiled FNV reader at 16,000 | Original checksum, exit 0 | Reports a different checksum and exits 4 | 4 |
| Genuine BTI-linked executable reading at 2,680 | Marker found, exit 0 | 3 | 3 |
| Second overlapping PT_NOTE | Marker found, exit 0 | 3 | 3 |
| Opaque secondary program owner | Marker found, exit 0 | Short 3, growing SIGSEGV | 3 |
| Two previously repacked readers | Marker found, exit 0 | SIGSEGV | SIGSEGV |
| Negative input with forced BTI property on incompatible startup code | SIGILL | SIGILL | SIGILL |

The opaque input differs from the second-NOTE input in the type of its secondary header. Its SHA-256 is `0741fb7c6bc851ae4557728930c36ff7ebd15aabd42332fbffd5241baf9fb45b`. Before stripping the new growing file, the runtime probe reports the complete table at 196,608. GNU strip places the file table at 65,552, where the backing LOAD translates it to VA 131,088. Although the stripped file's PT_PHDR also names VA 131,088, all four growing outputs fault before the preload probe reports. The corresponding four upstream outputs and the stripped original start and report the missing marker. These reads establish the failed application observation. They leave the precise instruction that faults undetermined. [File and virtual coordinates](geometry.py) · [Raw tool output and preloaded guest diagnostics](native-controls.json.gz)

All twenty installed Nix CLI and shared-library edits are byte-identical to 1b, match the requested paths, preserve NEEDED, and run the real client via the provider selected through `$ORIGIN`. The actual Nix scanner drops the old reference in sixteen outputs. Four requests explicitly include the old path and retain it. On the separate original file with a 16,404-byte footer, all twelve commands preserved it exactly once at EOF and ran, with twelve matched empty-footer controls. [Nix, guest and suffix results](native-controls.json.gz) · [Suffix requests](suffix.py)
