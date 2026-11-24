# Which dependencies does the command print?

The public query elects the first sections named `.dynamic` and `.dynstr` independently. Among the complete DYNAMIC rows, in order, it prints the string at the operand of every DT_NEEDED until the first DT_NULL or the end of the section. Empty and repeated names each produce a line. A later invalid operand leaves preceding lines on stdout. The command prints after earlier path edits and before dependency mutation. The upstream source fixes these choices directly. [Query](https://github.com/NixOS/patchelf/blob/2b4b49d36b62690860414dd127f567be4f1f3208/src/patchelf.cc#L2196-L2210) · [Section names, alignment, termination and rounded row bounds](https://github.com/NixOS/patchelf/blob/2b4b49d36b62690860414dd127f567be4f1f3208/src/patchelf.cc#L635-L674) · [Publication order](https://github.com/NixOS/patchelf/blob/2b4b49d36b62690860414dd127f567be4f1f3208/src/patchelf.cc#L3019-L3045)

| Original package or command | Previous Lean | Proposed Lean and upstream |
|---|---|---|
| Normal DSO with two live providers | Printed first, keep | Printed first, keep. All three loaded and returned 22. |
| Earlier named pool says other, linked and mapped pools say first | Printed first, keep | Printed other, keep. The same package still returned 22. |
| Earlier named DYNAMIC with a repeated row, unrelated invalid pathname index, nonzero NULL operand and subsequent invalid dependency index | Refused duplicate SHT_DYNAMIC before printing | Printed keep, first, keep. |
| Same active rows at bounded exhaustion with eight trailing bytes | Refused before printing | Printed keep, first, keep. |
| Later bad dependency index follows an empty name and first | No lines, duplicate table error | Empty line, first, then a string-index error. A preexisting output destination survived. |
| Print plus replacement on the normal DSO | Source names before publication | Printed source first, keep. A fresh read returned replacement, keep. The loaded DSO returned 34. |
| ABI change and print on two files, with a late bad index on the second | Old print on the second refused before reaching a name | Completed the ABI change on the first file. Printed its names and the valid prefix of the second file. The second file preserved its bytes and mtime. |

The probes use a GNU-linked DSO with two genuine provider functions. The maintained test checks bytes and mtime on each successful query. A debug companion generated with GNU objcopy had two named SHT_NOBITS entries. Both upstream and the proposed command attempted to read the named pool's file bytes and diagnosed its non-NUL last byte before the unbacked DYNAMIC section. A zero-size named pool gave the same error. A nonempty all-zero pool printed a blank name. The compact command still validates the whole section directory and its section-name table through `Section.rows` and `Section.stringTable`. Its source domain remains narrower than upstream on unrelated structural faults. [Maintained test](../../../editor/tests/comparison.py) · [Observed streams, file states and process results](package-results.json)

## Query and cache erasure

A cache-bearing DSO had a valid note and a first named pool that said libother.so, while the original SH_LINK and runtime table still supplied libfirst.so. With `--print-needed --remove-needed libother.so`, proposed Lean printed libother.so and libkeep.so, kept the complete source file including its note, and still returned 22. Earlier Lean retained the same bytes while printing libfirst.so. Replacing the erasure predicate with the new named query removed the note even though the proposed deletion changed no runtime dependency. Upstream removed the dependency row and note, then the process failed to resolve package_value. This is an observable difference in deletion on disagreeing owners. It limits the parity claim to the printing operation and the tested ordinary combined commands. [Three editors and substituted predicate](package-results.json) · [Package construction and replay](compare.py) · [Existing erasure phase](../../../editor/Editor/ResolutionCache.lean)

## Source law and measured cost

The executable selects the named inputs once, uses the strict reader's row decoder with a bounded-exhaustion policy, and performs NEEDED lookups in order. `Dynamic.neededLines_source` assumes successful named input election, the number of complete rows, the original non-NULL cells in a supplied prefix, and either exhaustion or the next original NULL cell. It proves the exact list of per-line lookup results on the original bytes in both ELF classes and byte orders. Its conclusion concerns the query interpreter. The public process tests establish the IO and multi-file observations above on the enrolled packages. [Implementation](../../../editor/Editor/Dynamic.lean) · [Kernel-checked statement](../../../editor/Editor/DynamicPrefixProof.lean) · [Public caller](../../../editor/Main.lean)

The isolated executable used product `ceb7cec46` and its published proof distribution `247ff0e05`. The nineteen historical theorem statements retain their digest. The new theorem passed the axiom audit and the full cold-start `leanchecker --fresh Audit` check with Lean 4.36.0-rc2. The full maintained package comparison passed in the available native environment. Its optional big-endian, foreign relocation, ARMhf and i386 guest checks lacked their requested tools or sysroots. The official-suite and joined-transformer observations belong to the integration release. [Isolated patch against distribution 247ff0e05](isolated.patch) · [Build, source and interface digests](measurements.json)

| Physical lines at the isolated endpoint | Base | Proposed |
|---|---:|---:|
| Main import closure | 3,718 | 3,746 |
| Other product proof modules | 665 | 682 |
| External project proof clients | 536 | 536 |
| Lean union | 4,919 | 4,964 |
| Native adapter sources plus Lake | 140 | 140 |
| Proof-package support | 101 | 101 |
| Entire editor and standalone proof package | 5,160 | 5,205 |

The query tests add 55 maintained Python lines. The proof distribution's pins, verifier and previous receipt occupy another 126 lines. The release's new receipt size must be measured on that release. [Source inventory](measurements.json)

The existing `Section.named?` reacquires and decodes a whole table for each call. The selected query shares one acquired table across the two names. `SymbolVersion.named` already builds a local resolver but returns a version-row reading. A compiled shared resolver for these two families removed five lines in Dynamic and two in SymbolVersion and added five in Section, saving two ordinary lines overall. It passed the actual dependency-query and DSO tests and built the DYNAMIC proofs. Its complete proof/client and release matrices were outside that comparison. [Exact shared-resolver variant](shared-reader.patch) · [Original symbol reader](../../../editor/Editor/SymbolVersion.lean) · [Original section operations](../../../editor/Editor/Section.lean)

For an isolated reproduction, export `editor` from `247ff0e05`, apply `isolated.patch` at the archive root, build `patchelf` and run `editor/proofs/check`. Build the reference from `2b4b49d36:src/patchelf.cc` with `g++ -std=c++17 -O1`. The diagnostic substitution changes only Main's local dependencies function to `fun file => do (← Dynamic.neededLines file).mapM id`. Run `compare.py UPSTREAM BASE PROPOSED SUBSTITUTION` against the maintained test source. Two native replays agreed on status, stdout, stderr, byte equality, note presence and linked calls. The generated directory name can change absolute byte lengths. [Recorded binaries](package-results.json)
