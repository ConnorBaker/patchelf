# Ordinary forced SET on equal spellings

The actual `Patchelf.CLI.runFlags` interpreter ran against production f676598b and the final Flags source e8deb2a0 (artifact 6e869630). Both used the same original files, literal arguments, output paths and working directory names. The selected helper's result was queried separately. Neither product was rebuilt for these controls.

| Linked and mapped inputs | Selected helper | Actual ordinary commands |
|---|---|---|
| Both RUNPATH, requested spelling already present | Retags both physical rows | Both produce RPATH in both roles |
| Linked RPATH, mapped RUNPATH, same spelling | Retags the mapped row | Only file offset 196624 changes. The two exported results change from 71/99 to 35/99 under the alternate provider environment |
| Both RPATH, same spelling at indices 69 and 120 | Identity | Both keep the entire file |
| Linked RPATH:69 and mapped RUNPATH:120, equal spellings | Retags the mapped row | Both keep indices 69 and 120 and both complete strings |
| Both RPATH, index 121 resolves to a different spelling | Declines | Both change the mapped index to 69 |
| Mapped cache on the mixed input | Declines | Both retag via the existing route and preserve the complete cache note |
| Mapped cache, both already RPATH | Identity | Both retain the complete cached file |
| Exported one-byte object overlaps the low tag byte; SET receives the original spelling | Declines after checking the emitted object | Both public calls refuse with the retained-object diagnostic and preserve the sentinel |
| Same call with the object one byte higher | Offers the retag | Both public calls succeed with identical emitted bytes |

The old and selected commands also agree on the inverse 29/15 role order and the double-RUNPATH case with equal authority at different indices. Both actual output files retain the distinct original indices. The full array hashes appear in `other-directions.json`.

## Debug changes eligibility in the existing caller

On the changed-spelling source 55444970, plain SET and `PATCHELF_DEBUG=1` produce f57f75d5. With the literal `--debug` argument the eligible route changes. The output becomes 0aed4781, 14 bytes differ from the input, and stderr records the class-indexed realization. The frozen f676 binary independently reproduces these three outcomes. The actual Nix scanner finds no obsolete hash in f57f75d5 and does find it in 0aed4781. The selected experiment preserves this observable difference.

## Replay

`matrix.json` records source and destination digests, stdout, stderr and return status for actual caller pairs. `observations.json` records the associated reader, scanner and native results where enrolled. `file-effects.json` also includes in-place success, in-place refusal, missing source, missing destination parent, inverse mode and unforced calls. Diagnostic paths in the replay matrix are normalized to its fixture basename.

Supply a JSON object mapping the `input` labels in the matrix to local regular files matching their digests. The original split-store library is 55444970. The role-root mutations, each a little-endian 64-bit (tag,index) pair, are at 0x20010 and 0x30010. The `equal` fixture additionally stores a second copy of the path at .dynstr+120. The `unequal` fixture indexes byte 121 instead. The cached mixed and all15 inputs are the corresponding ordinary f676 `--build-resolution-cache` results under the same providers directory. The low and high exported tag aliases are the earlier version-mode object's `tag.so` and `tag-high.so`. Disjoint input families retain separate original hashes.

Run `python3 replay.py --lean LEAN --old PARENT_IMPORTS --new SELECTED_IMPORTS --files FIXTURES.json --out NEW_DIRECTORY`. Add `--case mixed-plain` to exercise one case. Input mode bits should match the recorded fixture. For inputs with a strict output-mode check, the output receives the input's executable permission bits. `Selected.lean INPUT TEXT` queries only the candidate's helper.

The first scan of cached inputs used symlink fixture paths. Nix also scans a symlink's target spelling. The recorded cache sources were rescanned by passing their resolved regular-file paths. A first portable test also preserved an earlier temporary filename in stderr; the replay matrix now uses the same source basename as the runner.

The final receipt covers 35 replayable matrix pairs, six file-effect pairs, three further independently varied tag/index directions and four validation or VERNEED boundary pairs (48 total). Each matched pair compares the old and certified public interpreter result. The three alternate directions were checked against the exact original and prior output bytes. The recorded scanner and guest observations apply to those actual input and output byte identities. Two larger preliminary installed-Nix cache runs belong to earlier sources. The certified caller's six genuine small-cache public pairs cover changed and identity cases directly. The separately labelled baseline binary cache results record only production f676.

The intermediate d315765c helper incorrectly offered a candidate that changed an exported byte on its source-spelling request. Its public caller still caught the error. The final e8deb2a0 helper checks that changed output before returning it. It declines the low-byte case and accepts the neighboring high-byte case. In the all-RPATH identity cases, both a self-linked VERNEED and a distinct legitimate VERNEED pool leave the stored file unchanged. A genuine edit has stricter source obligations.
