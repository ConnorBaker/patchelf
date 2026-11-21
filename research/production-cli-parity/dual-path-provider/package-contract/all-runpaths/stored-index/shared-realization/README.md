# Sharing the tag-only and stored-index package constructors

Both constructors now use one proof from the original row and pool observations to the actual emitted bytes. The two operations still have different acceptance conditions. When spelling Z is stored at indices 73 and 328 and the last path references index 72 with another spelling, only the stored-index operation may change that index. When it already references 328 and spells Z in both elected pools, both operations retain 328, even if 73 occurs earlier. The controls compare every output byte and the exact refusal messages. [Index comparisons](cases.json)

The shared right-to-left row traversal retags every RUNPATH and can change the value of the last path occurrence. The tag-only caller instantiates the value and spelling functions with identity. Its original `last`, byte license, physical tag assignments and prefix conditions remain exactly those of the dual-reader tag-only constructor. The stored caller supplies the selected constant index and spelling, proven from the two separately elected pools. It first tries the source index, then the first licensed common stored index. Matching an index preserves the actual spelling witnessed through its first NUL. The caller's extra spans can constrain this choice. The original retention theorem replays a successful size-indexed query when the selected spans contain its observed trace.

`readRowsWith` transports **successful** original lookups. Substitution may repair an invalid final index, so it cannot in general transport lookup errors. Identity retagging preserves lookup errors as well. The optional `PackageRpath.tag_refs` compatibility proof retains this stronger property. The declarations in that file are in namespace `PackageRpath`. A client that needs them should import `Decode` explicitly. A client that obtained `SourceAction` transitively through `RowEdit` should import it explicitly.

`Action.transport` produces the destination rights from the original rights and source assignment license. `Action.realize` uses those rights to certify the exact emitted bytes and the reopened linked and mapped results. The public tag-only and stored constructors, their original-resource sufficiency theorems and their observable fields retain their signatures. The old constant-case helpers `place`, `rowsFor`, `coords`, `readRows`, `selected`, `active` and the tag-specific `Action.repaired` remain available. Four research source leaves change in the shared patch. An optional fifth patch shortens the previous 39-line decoder proof to 25 lines. No repository file is physically removed and no production Lean source changes.

## Matched source costs

Entries give modules / physical Lean lines / project imports. The first three rows use bare constructor source. Both wire validation clients share one augmented Stored source containing its emission lemma. Counting that source once matters when charging the union.

| Actual imported roots | Former | Shared |
|---|---:|---:|
| Tag-only constructor | 24 / 4,733 / 29 | 24 / 4,798 / 27 |
| Stored-index constructor | 25 / 4,890 / 30 | 24 / 4,851 / 27 |
| Both bare constructors | 26 / 4,950 / 31 | 25 / 4,911 / 28 |
| Both bare constructors and explicit historical Decode | 26 / 4,950 / 31 | 26 / 4,936 / 29 |
| Stored wire validator | 52 / 15,138 / 96 | 51 / 15,100 / 93 |
| Stored and tag-only wire validators | 53 / 15,230 / 97 | 52 / 15,192 / 94 |
| Both validators, retained query, count and explicit Decode | 55 / 15,278 / 99 | 55 / 15,265 / 97 |
| Previous row plus both public file runners | 57 / 15,309 / 101 | 58 / 15,296 / 102 |
| Previous row plus cross-version comparison evidence | — | 59 / 15,329 / 103 |

The source-bound 33-line Comparison leaf proves the same complete placement plan and winning search for every input. It contains the two frozen source expressions, whose text the replay checks. Neither executable nor either source qualification or validation proof imports this leaf. A historical self-comparison follows by reflexivity. If retaining the cross-version evidence is part of the deliverable, the inclusive total is 20 lines above the former complete graph. Reusing both constructors while retaining both validations and existing helper APIs saves 13 lines before that evidence. A tag-only user pays 65 lines. [Bare bindings](joint.json) · [Validated stored bindings](wire.json) · [Complete successor bindings](all.json) · [Matched former bindings](prior-all.json)

## File and validator clients

The old tag runner compared the entire mapped and linked rosters after writing the destination. A real DSO with distinct earlier NEEDED spellings returned status 1 despite publishing the correct bytes, including on byte-identical identity. The new common file runner checks each role against its own source roster before writing. Both wanted-path cases return 0, and the DSO returns 37. A genuine missing-name refusal preserves a preexisting destination and its mode. The two old runners total 31 lines. The common entry plus its two new specializations also total 31 lines. A write-only existing destination (mode 0200) can be overwritten successfully and then fail the separate reopen with permission denied. Sentinel preservation applies to edit or semantic refusal before publication. The runner does not implement atomic filesystem replacement. [Actual publication controls](publication.json)

The stored validator is the original d8392a31a `Wire.validatedStored` with one proof step added in the private output equation. The older tag validator from 11e67eaf3 is independently included as TagWire. Its source admission still requires the same linked and mapped roster. Both versions of the measured union carry the same migration to the dual-reader rights and the same typed validator transport. A historical retained-read demonstration that destructures the old single-roster acquisition needs one more wildcard on either dual-reader version. The retained-query theorem itself recompiles.

Run the single source recovery with `python3 replay.py --sdk /path/to/lean-4.29.1/bin`. An optional `--lower /path/to/verified/product` reuses matching product interfaces. The replay kernel-checks the research roots, verifies source/interface/direct-import bindings and runs the actual validators, DSO loads, moved-package and file-publication controls. These are package research operations independent of ordinary patchelf FORCE.

## Apply to a file

Use the existing [standalone package command](../replay.py) and an unpacked matching Lean 4.29.1 SDK. From any working directory, make a writable destination with the required executable mode, then run one of the following. Single quotes preserve a literal dollar sign. An empty path can be passed as `''`.

```sh
cp -p source.elf output.elf
chmod u+w output.elf
python3 /path/to/stored-index/replay.py "$SDK/bin" --apply-tag source.elf '$ORIGIN' output.elf
python3 /path/to/stored-index/replay.py "$SDK/bin" --apply-stored source.elf '$ORIGIN' output.elf
```

Check out the commit recorded by each historical comparison before running its command to recover its original implementation. Running the same script against the current relative runner separately checks output equivalence. The existing `--apply` spelling selects the stored operation. Tag-only keeps the numeric string index and requires the requested text to be the final original path in each role. Stored also permits a licensed common new index. These entry points dispatch to the shared TagFile and StoredFile implementations. Each invocation recovers the 17 Git-pinned product modules, compiles only the selected entry’s upper closure, verifies its actual imports and source/interface hashes, kernel-checks the entry, and executes it with `lean --run`. The complete tag file entry imports 26 modules / 4,824 lines / 30 edges. The stored entry imports 26 / 4,878 / 30. An optional `--lower` reuses those 17 matching interfaces. The standalone runner grew by 18 Python lines. This path needs the Git objects, Python, patch and the matching SDK. It bypasses fixtures, Nix store binaries, guest execution and the wire validator build. Whole-file validity and loader behavior are separately verified by the full replay.

[Direct command controls](direct.py) generate a split-reader DSO outside the checkout. Each mode refuses a missing spelling before writing and succeeds on literal `$ORIGIN`. The successful file differs in exactly one byte, keeps mode 0751 and calls the selected provider for result 37. The generated DSO needs a C compiler, binutils and the host loader only when running this test.
