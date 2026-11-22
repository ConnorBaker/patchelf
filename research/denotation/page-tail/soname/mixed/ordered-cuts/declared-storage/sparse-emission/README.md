# The candidate's sparse assignment interpretation

`DynamicStorage.staged src s original tree d reads` returns a `Moved.Image src` together with three consequences. Its original roles are `s`. Running the actual `encodePathStorage` succeeds with the image's bytes. Every assignment fits the initial zero-filled file of `encodedFileSize tree`. The image itself gives `clean = emit base combinedWords`. Both ordinary and extended storage use this interface. [Executable source and proof](StagedStorage.lean)

Applicability uses original role election, the original section descriptor and its actual owner symbol entries, selected typed section placement, source and destination bounds, planned write exclusions, and equality of original backing when relocated. Eligibility does not call the proposed encoder, parse its result or demand target validation. A normal caller still supplies its selected layout. The research witness materializes the proposed byte array as its `clean` field. It makes no assertion about data outside the operation's enrolled readers.

The extended schedule instantiates the encoder's own `headerWrites` and `sectionWrite` at a bounded list of assignments. The same fold interpreted as ordered byte splices recovers the executable product exactly by `Array.foldl_hom`. It includes the descriptor and backing edits before the existing section writes. At the registered cut the compact footprint has 12 populated assignments, the extended one has 14. The earlier `ImageEncoding.render` and `inRange` theorems discharge the unchanged compact case. [Named equality and backing law](../StorageBacking.lean) · [Original cut and product comparison](Case.lean)

The width-41 source reaches body `7f51767c0d71`, then the actual `placedStringPool` bytes `a8cfd3625757`. Width 96 reaches `d89da06081e2`, then `c0041d8ca429`. Both bodies have 66,488 bytes before restoration and 67,113 after placement. These intermediate bytes precede cleanup and differ from the published output. With the marked foreign NULL owner the product accepts placement and later refuses the normal command. That negative distinguishes a successful placement from the full operation. Width 121 fails source enrollment. [Original, raw and placed hashes for 12 controls](bindings.json.gz) · [Full normal command measurements](../results.json.gz)

`StagedStorage` adds 88 lines of research code. Its complete compiler cone, including the parent product modules it actually imports, is 168 modules, 35,956 physical lines, 378 direct imports. The comparison with the selected cut adds ten modules for 178, 36,430 and 391. All four added proof roots passed kernel checking and the scoped axiom audit covered 64 declarations. These counts are independent of the larger chooser and public source contract. [Source/facet/edge bindings](bindings.json.gz)

With the candidate's original native source/facet prefix and the bound unforced research prefix from the public-contract replay, run:

```sh
python3 replay.py --sdk "$SDK" --native "$NATIVE_D111" --research "$UNFORCED"
```

The script compiles the five studies in a new temporary directory, traverses each compiler-reported project dependency, checks the native bindings, audits the four proof roots, verifies the case-specific actual placement equations, and compares all fields to the archived receipt. [Runner](replay.py) · [Unforced source reconstruction](../public-contracts/materialize.py)
