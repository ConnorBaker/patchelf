# Two-view path removal

This additive trial fixes the actual normal `--remove-rpath` operation on the four sorted i386 double-DYNAMIC inputs from the independent-9fe fixtures. The section table and each elected runtime table are compacted from their own ordered source rows; prior path spellings and distinct nonpath contributors are not merged. Each table supplies its own residual NULL. The shared source-row assignment function retains the original slot-relative MIPS adjustment. Source licensing checks agreement at shared bytes and preservation of the header, PHT, SHT and other enrolled section/segment payloads. The final normal operation still checks actual per-view string and runtime relocation readback.

All four normal removals emit `e30f39de0c80537b9f752afd936ac5e00df857a4c0819fe413f51a75c96d3868`. Repeated removal succeeds byte-identically. The i386 guest exits 127 without a provider, 35 with provider `a`, and 88 with provider `b`. Actual `readelf -sW` and `-rW` results agree with each original source. These are finite executable observations, not a general loader theorem.

The compiled source theorems establish useful success of the actual shared compaction worker from source-copy assignment success and finite source-byte licensing, its exact assigned bytes, its protected reads and unchanged size. `removeDynamicStrings_absent` proves actual public helper identity from successful source election and absence of path tags in every elected table. **Independently useful changed-source success through the final target selector/string/relocation checks is still open.** No target-check success or writer WP is presented as a source condition. This is not completion of the requested source-useful nontrivial operation.

Against exact parent `8101cd114e531b410dc2737e61dfe89b7420d137`, the two Lean files add 145 physical / 127 nonblank lines. Proofs and runtime are mixed. This preserves the existing NEEDED-removal branch and adds the shared path-compaction branch; no code retirement or whole-concision claim follows. Four actual reverse-dependent production modules were rebuilt; 88 retained setup artifacts were checked, along with 4,773 actual transitive artifact bindings and all selected project source identities. The two changed/new modules' 88 owned declarations use only standard axioms. This is not a cold full build or an independent review.

Build with the parent-compatible Lean 4.29.1 SDK in `lean/`:

```sh
/path/to/lake build patchelf
python3 research/production-cli-parity/runpath-runtime-refinement/dual-path-removal/replay.py \
  --cli lean/.lake/build/bin/patchelf --fixtures /path/to/sorted/rows \
  --qemu /path/to/qemu-i386-static --sysroot /path/to/i686-linux-gnu --out /new/output/dir
```

Run the build from `lean/`, then replay from the repository root. Fixture provenance/generation remains in the committed sibling `shadow-provider/independent-9fe`; the replay requires its `aa`, `ab`, `ba`, `bb`, `a/`, `b/` inputs. `review.json` records source and executable pins; compressed transcripts preserve the binding index and owned audit. Initial parser/type failures remain privately preserved, not recast as accepted evidence. Full command IO atomicity, arbitrary malformed sources, complete MIPS compatibility and general ELF/loader validity are outside this result.
