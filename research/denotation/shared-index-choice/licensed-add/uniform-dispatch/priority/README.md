# Choose an aligned prefix from the registered object byte

On the GNU AArch64 DSO with a declared object at address 128, ordinary ADD can retain that object, the previously addressed DYNAMIC and pool, and the requested provider. Revision `6ea77debd08e3bb03e06211d71ec5c366022748e` finds the layout in the existing prefix search. It moves the declared DYNAMIC to file offset 0xfbc0 while the original table remains readable at its original address. [GNU fixture generator](../shadow.py) · [Final product patch](stops.patch).

| File | Word at old VA 0x1ff78 | Live bytes 128, 129 | Equal earlier DYNAMIC + pool readings | Actual ADD checker | glibc provider, object |
|---|---:|---|---:|---|---|
| Source d02c7044… | 356 | 192, 254 | reference | original path | 37, 100 |
| Prior ordinary and certified prefix 22ba8c49… | 356 | 120, 252 | 10/10 | initial object data changed | 37, 100 |
| c4 ordinary stored b4692679… | 100 | 192, 254 | 0/10 | accepts | 37, 100 |
| Supplied LOAD extension 2a4de6ae… | 356 | 192, 251 | 10/10 | accepts | 37, 100 |
| 6ea ordinary prefix search aaa68d50… | 356 | 192, 251 | 10/10 | accepts | 37, 100 |

For each earlier root the reader re-elects the PHT and LOADs for one of the two activation modes at 4, 8, 16, 32 or 64 KiB, reads the original DYNAMIC VA through DT_NULL and obtains its string pool from its own STRTAB and STRSZ. An independent area comparison reads the original active table through its stop, the whole original .dynstr and the whole .text. Both new files agree on every read. All four outputs pass relocation retention and report the same complete rounded LOAD routing as the original. Byte 129 lies outside the one-byte header object. A process registering it as well could distinguish both adjusted placements. Every live value above was re-read in a fresh glibc process. [Actual role and object checks](Observe.lean) · [Live-byte reader](live.py).

The supplied alternative changes only the previous result's RW LOAD fields. Its active table, pool, symbols and section headers stay at the earlier result's positions. The highest permitted start at or below 0xfc78 is 0xfbc0 because the original offset 0xfec0 entails residue 0xc0 modulo 256. Moving the start back 184 and growing both sizes by 184 preserves both upper ends. The shared prefix and its address gap have room. A separate kernel-checked result computes the extremum and the five encoded field values with the real product schemas. [Residue law and exact reconstruction](residue/).

## Moving the same observer to another LOAD field

The one-byte program-header object is a local object-table declaration (`.symtab`), and the process probe reads its mapped address. The exported symbol `watch` reads the RUNPATH index elsewhere in the file. Moving only the local object's section and symbol from the low byte of `p_offset` (128) to that of `p_vaddr` (136) or `p_paddr` (144) preserves the original process readings. At all three sites the source byte is 192. For this writable LOAD each field decreases by the same amount when its start moves backward. Thus the same aligned start satisfies all three one-byte experiments.

Ordinary 6ea publishes at 128 and refuses at 136 and 144 with the destination intact. The output at the same feasible start, with the local declaration moved to correspond to each original, passes `checkAppendReady`, relocation retention, all ten old DYNAMIC/pool readings, code-area and routing equality. Each fresh process reads the requested byte 192 and the wider RUNPATH word 356 and returns provider value 37. The selector consults only protected bytes inside the file-offset field. This is a counterexample to treating refusal as evidence of insufficient space. On a source declaring zero physical address, `prefixField` keeps that field constant as the LOAD moves. [File construction and assertions](address-observer.py) · [All inputs, outputs and reads](address-observer.json) · [Actual selector](stops.patch).

Run `address-observer.py ORIGINAL OFFSET_OUTPUT SIBLING_PROVIDER ARCHIVED_NATIVE_ZST LEAN` with the same Lean import path as `Observe.lean`. Use the one-byte physical terminal original and the 6ea ordinary output named in the table above. The replay verifies the native hash and creates a temporary relocated package for the provider calls.

## Ordinary dispatch

Intermediate `806543b778f2d73d9ef27a1844d456dbbf975ffe` takes the existing eligible bootstrap placement first on the coupled family and checks its prepared bytes. When that candidate was constructible but failed the object check, any stored fallback must agree with the original bootstrap areas and enrolled address ranges. Publication calls the existing commit action once. A subsequent write/chmod failure does not restart selection. The original object and named path field determine coupling. The existing bootstrap writer has a separate nonzero-entry eligibility condition. This restores both earlier certified one-object files byte-for-byte and preserves their wider 356 reading. This intermediate chooser refuses on the two-observer input. [Intermediate patch](product.patch) · [17 actual commands](results.json).

The final comparison keeps that first attempt. When the earlier prepared file fails the ADD check, the caller acquires actual original object support on the PHT. For each aligned start the existing loop tests the emitted RW offset at just its supported bytes. Descending in steps of eight from 0xfc78, the first 23 starts disagree at byte 128. The 24th start, 0xfbc0, agrees. The ordinary serializer moves DYNAMIC and its pool together, including the declared sections and section-symbol assignments. The caller applies the complete ADD check, plus the original bootstrap areas and any enrolled spans, before publishing. The single-field filter cannot predict arbitrary conflicts in other scalar fields, and the first proposal can still fail. Its refusal establishes no general impossibility. [Automatic readback](automatic.txt) · [Supplied readback](extension.txt).

All 17 matched ordinary commands include the eight entry/spelling/uniformity controls, four widened-object controls, four terminal variants and the missing-spelling/high-byte case. All outcomes other than the two-observer file remain identical to 806, including earlier genuine refusals with untouched destinations. The separate four-byte pool extension for the widened object remains feasible. [Final commands](stops.json) · [Parent command, held-out flags and original source limits](../README.md).

## Theorem and costs

Both revisions recompile the actual RoleAppend.publication and the previously narrowed PrefixAdd.publication. The latter delivers the same specific file and commit action when its original resources establish that the source is uncoupled. On the actual first and repeated Nix glibc edits, 6ea produced the same b280fccf… and a74e2f35… files; the original qualifier again established 10 and 20 addressed-root observations. The coupled terminal siblings are ordinary runtime recoveries outside that narrower qualifier. The earlier unqualified concrete-file theorem cannot hold alongside the second declared object on the two-observer input because its certified file changes byte 128. There is no all-input source-to-publication theorem for the new coupled choice here.

| Whole roots | c4 | 806 priority | 6ea constrained search | Modules / direct edges |
|---|---:|---:|---:|---|
| Main | 34,745 | 34,756 | 34,763 | 146 / 342 |
| Main + FileResult | 38,828 | 38,839 | 38,846 | 220 / 462 |
| PrefixPublication | 36,858 | 36,856 | 36,863 | 185 / 403 |
| All three | 40,211 | 40,209 | 40,216 | 248 / 506 |

The new product costs 18 physical lines over c4. The file-proof adaptation saves 13, leaving five extra in the complete graph. The final caller may run a placement and complete ADD check twice, acquire object support on the PHT, reopen the old areas and still try stored. The filter visits up to eight offset bytes per start and scans the support list for membership. Seven-call warm-VM medians (c4 / 806 / 6ea) were 105 / 159 / 135 ms on the two-observer original, 104 / 73 / 73 ms on the single NOBITS observer, and 104 / 106 / 106 ms on the entry-zero uniform original. They include actual file IO and concurrent builds. They do not substitute for native timings. [Exact samples](vm-times.json) · [File proof](file.patch).

From the parent folder use `python3 -B priority/replay.py PRODUCT6031 PUBLIC6031 SDK_BIN` on AArch64 with GNU binutils and Lean 4.29.1. The replay reconstructs the source-checked c4 parent, checks 248 source records and 701 selected facets, rebuilds both reverse closures, checks both public kernels at each revision and runs both 17-command matrices. It independently builds the supplied layout and checks the automatic output from ordinary Main. [Replay](replay.py) · [Bound graphs](bindings.json.gz) · [Git revisions, incremental on c4](products.bundle).

The [independent native run](normal-native-6ea77debd/README.md) confirmed all 17 ordinary predictions, all 165 named verdicts, 84 installed ADD/SET outcomes and ten installed DSO calls. The previous option-scope limitation persists. Registering adjacent byte 129 as well makes this search refuse without touching the destination. Moving the enrolled object to another field in the same writable LOAD exposes a different omission in the offset-only search. [Original field movement experiment](address-observer.json).

The three temporary task refs were removed after loading both incremental bundles into a private bare repository seeded only with the shallow a2d8 prerequisite. It used no alternate object directory, passed full Git fsck and supplied the same Flags and BootstrapPrefix sources across all four revisions. [Recovered identities](recovery.json).
