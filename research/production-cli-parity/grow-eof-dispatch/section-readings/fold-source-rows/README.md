# Original section readings in layout and grow-at-EOF

`e00fe07e309639ac764860c08ffaf950d6f1a2d9` changes only the proof portion of `lean/Patchelf/Elf/LayoutEngine.lean` on selected `0e78e045c4c2b020fc8fca762fe9b515a6bd7a93`. The executable placement fold is unchanged. The kernel uses a single induction indexed by original section ordinal to prove what the fold appended. A verbatim entry equals its source. Otherwise the result equals the supplied transformation of that source at the aligned cursor, with the consumed interval bounded by the initial and current cursor using the **original** encoded size. An auxiliary predicate can register an extra obligation at each push.

The old value contract projects those readings with the auxiliary predicate set to True. It takes no geometry, validity, type-preservation or disjointness premise. For geometric placement the same readings project type, size and offset via the old transform specification. The auxiliary predicate then keeps track of disjoint pairs. It uses the old assumptions about verbatim sections. Each old public statement, including the two single-step geometry lemmas, remains available.

The normal layout proof uses section-zero and header/program-table premises to derive splice-region disjointness. The actual grow-at-EOF proof instantiates the same result with its appended-region base, starting cursor, and stale-section classification. Its name/content projection consumes the unrestricted value result. The source edit leaves both callers intact. A separate kernel theorem, `prefixCursor` in Controls.lean, uses the existing `Array.foldl_hom Prod.snd` and `Array.foldl_eq_foldl_extract`. For every original indexed prefix (even an oversized stopping bound), initial accumulator, and arbitrary transform, the cursor is exactly the scalar fold on that prefix. The production induction needs one old/new row case because it also provides an entry witness and pairwise disjointness. No second runtime cursor implementation is needed.

## Scope and cost

| Sources | Predecessor physical / nonblank | Candidate physical / nonblank |
|---|---:|---:|
| LayoutEngine | 1,649 / 1,499 | 1,446 / 1,294 |
| Main, 144 modules / 337 direct imports | 33,523 / 30,032 | 33,320 / 29,827 |
| Library, 64 / 203 | 21,961 / 19,548 | 21,758 / 19,343 |
| Default union, 157 / 418 | 38,058 / 34,144 | 37,855 / 33,939 |
| All tracked Lean files, 160 | 36,435 / 32,676 | 36,232 / 32,471 |

Both actual closures save the same 203 physical and 205 nonblank lines. A first comparison only shared the indexed fold induction and the final-element equation. It compiled at 1,480 lines; per-entry value and placement were still established separately. The adopted version also takes the per-ordinal transform/cursor reading only once. No macro generates copies of the deleted proofs. The separate API census and counterexample client are validation sources, with their sizes visible here, and do not enter a production closure.

Exactly 34 default modules depend transitively on LayoutEngine, including 26 on the path to Main. The candidate reverse and the remaining original bindings were checked on complete physical sources/facets. Both 157-module graphs have 785 file digests and 418 actual direct project import bindings; each recorded imported interface agrees with its producer. The former 144-node compiled input roster was checked against 42bf and the selected 0e78 product sources. The 13 library-only sources were obtained directly from Git. All 170 former nonprivate, noninternal LayoutEngine declarations retained names, elaborated types, binder names and simp membership. The census rejects any declaration relying on sorryAx.

## Boundary cases

- On one array with a NULL first section, duplicate one-byte sections, an aligned empty PROGBITS section, a NOBITS section of memory size 999 and a zero-alignment final section, the emitted offsets are 99, 4, 8, 16, 777, 16. The final cursor is 17. Empty file data can introduce alignment padding. NOBITS retains its old offset.
- An arbitrary transform changes all placed entries to the same NOBITS section at offset 777. It violates the old type/size/offset transform spec. The actual unrestricted value theorem still applies and the final cursor remains 17.
- Keeping two distinct nonempty source rows at the same file offset retains the values and fails the verbatim pair witness even though both end below the base. With actual layoutVerbatim, a non-NULL ordinal zero held at offset 4 and a fresh second row placed at 4 demonstrably violate the output PairDisjoint predicate. These examples rule out dropping the geometric premises.

## Reproduction

Run `python3 replay.py REPOSITORY BOUND_42BF_MAIN_PREFIX SDK_4_29_1` from the extracted packet. The script verifies the original Main inputs against parent.json.gz, builds the missing library modules and the actual changed reverse, audits both binding graphs, compares all 34 affected generated C files using their matched package metadata, and checks the public census and controls against both. It uses temporary directories. product.patch reconstructs the candidate without needing a private product branch. The canonical parent Main source/facet provenance is `ad16a8530:research/production-cli-parity/provider-name-retention/source-public/integrated-42bf/bindings.json.gz`. The actual normal native comparison uses `7810aa9f4:research/production-cli-parity/provider-name-retention/provider-only/native-42bfde9a/bindings.json.gz`.

## Compiler and native-link boundaries

All 157 runtime IR files agree byte for byte. For the 155 modules with IR catalogued in the normal 42bf native receipt, both observed digests also equal that normal digest. The two top roots, Main and the library umbrella, have paired old/new IR hashes; the archived normal receipt does not include those two IR records. All 156 other modules on the matched direct compilation route retain *all* their old source, public, private, server and IR digests. LayoutEngine alone changes source and proof interfaces.

Two failed shortcuts mattered. The first draft's use of a simp-generated unfolding equation emitted two extra C splitter functions. Unfolding the existing step definition in that proof restores the identical IR. In the verification driver, initial compilation of LayoutEngine without its original package metadata retained the IR but changed C symbol prefixes in four reverse clients. The matched reverse supplies the parent module's actual package identity and reproduces all 34 old generated C files. Neither discrepancy appeared in the public type census.

The normal default link contained 145 inputs; 119 lie outside this change's source reverse. Of the 26 affected linked modules, five could be rebuilt against fully authenticated normal inputs without a cold build. Each step checks 33, 36, 39, 57 or 60 imported physical facet assignments respectively, explicitly supplying the matching package and compiler imports. Both versions produce the exact 42bf native objects for LayoutEngine, GrowEOF, ProgramTablePlacement, Encoder and PoolGrowth. These include both linked direct importers of LayoutEngine. The sole other direct importer is the unlinked library umbrella. GrowEOF, ProgramTablePlacement, Encoder and PoolGrowth independently reproduced their original normal public interfaces too.

The 21 other affected linked modules have paired IR and C comparisons, but the full original normal compiler inputs are unavailable on this tier. For context, `objects-mixed-inputs.json` gives the normal-package C-emission test using the same inherited research interfaces on both sides. All 34 candidate C files agree with their own before/after comparator there. Only two of the 26 linked objects reproduce the archived native object from these mixed inputs. Restoring actual normal inputs lifts that to the five in `canonical-objects.json.gz`. Completing the rest this way would require replacing 90 additional, unchanged non-reverse module interfaces from this particular donor. No complete binary was relinked, and the prior native suite remains recorded against 42bf.

To recheck the five exact native inputs, run `python3 native-objects.py REPOSITORY BOUND_42BF_MAIN_PREFIX SDK_4_29_1`. It reads the recorded normal roster from the repository, checks named imports, compiles only those five translation units on each side and compares all ten objects to the original normal link. It never links an editor.
