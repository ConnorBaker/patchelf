# Replaying the bounded role proofs

The five comparable roots are the original-source and relocation witnesses, their theorem roots, and the sequence's relocation theorem. The counts include their compiler-selected project dependencies. [979 measurements](979-cost.json) · [A measurements](A-cost.json) · [B measurements](B-cost.json)

| Actual root | 979 physical lines | A physical lines | B physical lines |
|---|---:|---:|---:|
| OriginalMeaning | 10,884 | 10,818 | 10,877 |
| PathSequenceRecords | 11,875 | 11,809 | 11,868 |
| StoredPathRole | 10,810 | 10,819 | 10,827 |
| OriginalWitness | 10,938 | 10,872 | 10,931 |
| RoleWitness | 10,865 | 10,874 | 10,882 |
| Union, each source charged once | 11,984 | 11,918 | 11,977 |

B's five-root union uses 37 production modules (10,239 physical lines) and 31 research modules (1,738). Against 979, production grows by 21 lines and research shrinks by 28. A and B accept different layouts. A's count describes the bounded DYNAMIC scan with the previous linked/runtime STRTAB agreement. B's CommonCapacity, CommonObserved and SourceBoth add nine research files and 390 physical lines to the union. All eight roots together consume 77 files and 12,367 physical lines. SourceBoth alone consumes 12,189. The joint audit records the axioms of the source-to-result theorem, its standalone removal and the independently declared reader laws. [Joint axioms](audit.txt)

## Inputs and commands

Use Lean 4.29.1 for linux_aarch64, the built 9796eb3d production checkout and the verification stage from the earlier 9796 reader-sharing replay. A completed original-path stage can supply previously checked objects through the optional --prior-objects argument. Without it, this replay compiles missing research objects from the inputs. It takes filesystem paths supplied by the caller and runs without ELF fixtures. It checks the frozen digest of the existing production patchelf binary. [Shared-stage replay](../replay.py) · [Prior path stage](../original-path/replay.py)

~~~sh
python3 replay.py --variant B --sdk "$SDK" --production "$PRODUCTION" \
  --shared-stage "$SHARED_STAGE" --prior-objects "$ORIGINAL_PATH_STAGE/olean" \
  --out "$NEW_OUTPUT"
~~~

Use a new output directory for each run. Variants 979, A and B select the contents of production commits 9796eb3d, bc43eaad and 3d4db3fd, respectively. The ledger stores exact source SHA-256, compiler imports, module owner, physical and nonblank line counts, and every present Lean artifact facet. Patches reconstruct the changed sources from the 9796 production and 845382c9 research inputs. The additional research sources are included. The replay reuses a module only when its complete project ancestry matches the selected source and its available compiled facets match. It checks each fresh module's project imports and transitive dependency facets before compilation, then verifies all bindings and dimensions on the resulting graph. An optional --cache accepts a completed replay and repeats these ancestry and facet checks. B also invokes the kernel checker on the theorem roots and compiles the joint axiom audit. The two executable witnesses each export main and compile individually.

The SDK binary and directly imported SDK artifact facets are pinned. Counts cover project and package source. The SDK imports are recorded separately. The artifact comparison covers generated IR wherever the pinned compiler emitted it. Native command behavior has its own runtime evidence.
