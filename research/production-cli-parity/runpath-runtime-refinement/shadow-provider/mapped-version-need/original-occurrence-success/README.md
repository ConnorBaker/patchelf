# An original ELF suffices for a public two-name swap

Lean proves a successful call of the actual production replacement function and the action of the normal process entry point on two simultaneous, cyclic NEEDED substitutions. The caller supplies the original file. The executable qualifier derives the location and contents of every changed word, checks original-file resources and returns the proof with the sparse writes. The theorem includes both the linked interpretation and the actual version check on the emitted bytes. [Source qualifier and theorem](source/QualifiedSwap.lean) · [production branch and IO join](source/PublicSwap.lean) · [original-source realization](source/OccurrenceCertified.lean)

The process conclusion is conditional on reaching the read of the supplied input. For the exact command below, the conclusion is equality to the real output action. That action performs the remaining filesystem operations and can report write or permission errors. The small proof replay function writes the certified bytes. On the independent run its new file had mode 0644 and the production output was executable. [Normal argv proof](../two-public/README.md) · [byte replay](source/QualifiedWrite.lean)

```sh
patchelf --replace-needed libchoice.so other.so --replace-needed other.so libchoice.so \
  --output published.elf input.elf
```

## What the source establishes

For an old dependency or version provider name, the pure production action takes the last matching pair in its supplied list (`options.reverse.lookup name`) and otherwise keeps the old name. The two keys in this literal swap are distinct. The separate [raw argv cases](../raw-eed.json) exercise duplicate keys at the actual command boundary. Apply that function once per original occurrence. A physical field shared by several readers needs one integer whose decoding in *each* reader's own string pool gives that reader's requested name. Separate physical fields can have different integers for exactly the same name. The linked and mapped source occurrences in these ELF32/i386 controls use indices 31 and 42 for `other.so`. Applying the operation sequentially would collapse the swap. [Source resources and per-word law](source/OccurrenceProof.lean) · [production planner](../../../../../../lean/Patchelf/Elf/NeededSpelling.lean) · [fixture construction](../occurrences.py)

Three checks matter for the normal command.

1. The first production family has priority. The source qualifier reconstructs its original linked assignment and any GNU filename repair. The linked names would change, while a separately mapped dependency name would still disagree. Two effective original keys exclude its singleton fitting branch. This derives actual refusal for every page size. Varying the same sources to one replacement or an empty request instead gives earlier-family success. [Branch proof](source/EarlierSelected.lean) · [six controls](../../../../runtime-relocation-origin/implicit/earlier-swap-versions/README.md)
2. The joint planner reads each original name and finds compatible assignments. Its ordered linked names and VERNEED auxiliaries, the two actual mapped role views, version bindings, hash lookup route, relocation operands and selected NOTE observations follow from source-backed reads and the elected words. Source eligibility inspects original words and window contents, requested projected rows and byte compatibility. It never invokes the writer or the destination observer as an eligibility test. Some proofs mention the destination in their types because they establish what the production readers will return. [Realization](source/OccurrenceCertified.lean) · [actual version, symbol and relocation checks](source/OriginalObservations.lean)
3. The source cache absence read, class, command operands and first-branch refusal establish which successful production path reaches publication. The normal process still handles filesystem effects. [Public join](source/PublicSwap.lean)

The demonstrated source family is limited to supported i386 sections and runtime roles, compatible stored text at the elected fields, a source cache-absence trace, empty projected VERDEF, empty exercised GNU symbol lookup and the source-qualified GNU requirement/symbol/relocation layouts. On the versioned fixture the single live group includes a real `VER_1` auxiliary. The unversioned fixture lacks both a GNU requirement and VERSYM. The separate `zero` singleton control still carries reachable version records with a zero count declaration. Other ELF classes, general hash routes, arbitrary provider exports and universal execution behavior remain open.

## Adversarial controls

| Original file | Replacements | Changed bytes | Public SHA-256 prefix | i386 exit before / after |
| --- | --- | ---: | --- | --- |
| Absent version data | Two-way swap | 4 | 85a0ebc2 | 35 / 88 |
| One version group | Two-way swap | 5 | 64180b4a | 35 / 88 |
| One version group, one effective key | One replacement | 3 | 01b49465 | 35 / 88 |
| Zero count, reachable group | One replacement | 3 | 19529ecf | 35 / 88 |

The first two rows exercise the full source-qualified command theorem. The last two exercise the original-source occurrence producer and independently compare its bytes to normal production dispatch. On single replacements the earlier fitted branch may produce the same bytes. The native record pins the selected production editor, guest interpreter, two providers, source and emitted files, and every changed byte. [Native results](native.json)

A version-index alias discriminates names-only acceptance. The joint name assignment succeeds, but writing the inferred GNU filename index would also change a demanded symbol version from 8 to 42. The source qualifier rejects the conflict. Running an intentionally unguarded output in the recorded provider world changes exit 35 to a lookup failure for `choice@VER_2` (127). Separating the fields restores exit 88. This also explains why equal requested names and successful readback of three dependency-name views give insufficient evidence of packaging behavior. [Alias record](alias.json)

## Maintained cost

On production **eed16cfa19699af010f55ccafcdfa1b830ea576c**, the global procedure imports 84 production modules, 25,044 physical lines. The original-source occurrence producer adds 32 research modules and 1,982 physical lines over its own production cone. The complete global theorem adds 48 research modules, 2,662 physical lines over the global procedure, for **132 modules / 27,706 physical / 24,889 nonblank**. The proof file-writer adds six physical lines. The archive ships support modules once while the main proof sources are directly readable. [Compiler-derived per-module inventory](cost.json)

The previous finalization proof accepted both the original and an incoming candidate and used 34 research modules / 1,951 physical lines including its replay CLI on an earlier production tree. The new calculation derives the candidate, validates actual branch priority, and connects to actual process IO. Original geometry is captured more than once in the checks for the earlier and joint policies. This closes the public source-success gap for the stated family and gives no overall concision or production retirement credit. [Earlier finalizer](../certified-finish/README.md)

## Reproduce

Use an independent checkout of the production commit above, its Lean 4.29.1 SDK and the production build. In its `lean` directory build the public executable with `lake build patchelf`. Pass the matching native executable and the SDK's `bin` directory explicitly.

```sh
python3 replay.py --product "$PRODUCT_CHECKOUT" --sdk "$LEAN_SDK/bin" \
  --exe "$PRODUCT_CHECKOUT/lean/.lake/build/bin/patchelf" --out "$NEW_DIRECTORY"
```

The replay builds the research sources against the supplied production modules and exercises both certified paths and the version-alias refusal. Full source digests, output byte equality and actual process effect are independently checkable. A rebuilt executable can have a different binary hash.
