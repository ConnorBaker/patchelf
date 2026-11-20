# Ordinary suite on 47a03cba

The Linux AArch64 run of the frozen 47a03cba executable passed 65 upstream scripts and 80 local scripts. Nine upstream scripts and one local script skipped. The status of each of the 155 scripts matched d08b074f. The seeded rewrite property also reproduced all 31 attempts, including six skips. [Source, digest and counts](summary.json) · [Per-script logs, commands and input hashes](results.json.gz)

| Comparison with d08b074f | Result |
|---|---|
| 74 pinned upstream scripts, including the separate invalid-ELF invocation | 65 passed, 0 failed, 9 skipped |
| 81 local scripts archived from the exact product commit | 80 passed, 0 failed, 1 skipped |
| Rewrite property with seed 20261119 | 25 passed, 0 failed, 6 skipped. Full log matches after normalizing the work-directory name |
| ABI matrix, compound edits, APT guest and raw-byte ARM and s390x controls | Every recorded field matches, including output digests and refusal diagnostics |

The product commit changes the handling of section-header information during cache erasure. Both suites use identical script inputs on the two commits. The collector verifies the upstream script and fixture digests and tool versions. All 81 local script digests and all eight runner sources match the preceding run after substituting the new candidate path. These controls establish regression coverage on the recorded inputs. Root separately exercised the new cache-erasure cases. [Earlier suite](../whole-d08b074f/README.md) · [Field comparison](compare.py)

The binary SHA-256 is 0249c776dbc07a971a5906edd7cb4abe7c9d7379e3e0ba70677f999b62332440. Root supplied the build with 19 freshly rebuilt modules, 98 inherited modules and 7,083 compiler bindings. The suite launcher verified the commit and executable before starting the six lanes. The completed receipt SHA-256 is fe2487c3a749951170433998ad913408131220313eccceb7d626ba4d7b52bfc0. Both receipts, individual property output, official case logs, independent comparison and exact launcher are included in the archive. [Build and suite receipts](results.json.gz)

The upstream skips were verdef-relocate, set-rpath-rel-map, remove-rld-map-rel, large-page-dynamic, executable-header-rewrite, executable-page-growth, header-load-pht-growth, short-first-segment and strip-gap-rewrite. The local skip was version-section-references. All remain visible as skips in the totals.
