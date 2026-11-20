# Runtime version demands across arbitrary byte assignments

On product `9e5495de`, successful `Window.ready` certifies that reading the original and emitted files returns the same ordered GNU version demands. The reader obtains DYNAMIC from the supplied role's program-table origin, reads the pool designated by its actual DT_STRTAB and DT_STRSZ, and follows the version parent and auxiliary records. Each demand includes the provider spelling, requirement revision, and ordered auxiliary hash, flags, index and spelling. A separately compiled equality checks that both the slot and physical-window qualifiers use the same reader. [Qualifier](WindowElection.lean) · [Reader equality](SameDemandReader.lean)

The qualifier takes the original view, bytes and role, plus a proposed list of file writes. Each registered provider or auxiliary designates a span from its elected pool's physical offset plus its own index through its first NUL. The original byte license permits a write across that span when the shared bytes agree. A separate check covers each 16-byte version record. The proven endpoint uses `StoredNeeded.emit` with exactly the supplied writes. A normal encoder's equality to that expression is a separate obligation. [Registered spans and proof](WindowDemands.lean)

The original view, ordered LOAD layers and program-table origin stay fixed. The qualifier requires a unique present VERNEED root, affine file backing for each elected record and the selected pool, and successful original demand traversal. It compares the original role's pool contents to the physical span selected by the predicted rows, and applies the license individually to that role's source occurrences. Different roles can select different physical pools. The license permits arbitrary valid assignments elsewhere, including a write to another pool at the same numeric string index. Reacquiring the whole role list from changed ELF headers, section-linked demands and guest execution have separate observations.

| Standalone endpoint | Slot-specific research modules / physical lines | Window research modules / physical lines | Product modules / physical lines |
| --- | ---: | ---: | ---: |
| Supplied DYNAMIC rows, reopen pool and demands | 15 / 1,069 | 10 / 696 | 45 / 11,816 |
| Reopen DYNAMIC, pool and demands | 30 / 2,315 | 25 / 1,936 | 47 / 11,960 |

Each comparison checks that the exact product module sets agree. The full physical-window endpoint saves 379 research lines across five modules on this proof graph. The slot-specific branch also proves the contents of the whole rewritten pool. The window branch certifies the registered version observations even for writes outside that pool. The comparison module imports both branches and is charged separately. [Source, artifact and import hashes](bindings.json.gz) · [Standalone and comparison costs](cost.json)

Run from this directory with a built product checkout of `9e5495de` and Lean 4.29.1. A completed parent verification can supply `ELECTED_BUILD`. Its strict source catalogue and binding receipt are in the sibling elected packet. The window verifier regenerates the registered-name theorem using the committed projection in `54a8e33f`, checks every inherited source and object against that receipt, and compiles and kernel-checks the five additional leaves.

```sh
python3 ../verify.py --elected --sdk "$SDK" --product "$PRODUCT_LEAN" --out "$ELECTED_BUILD"
python3 verify.py --sdk "$SDK" --product "$PRODUCT_LEAN" --parent "$ELECTED_BUILD" --out "$WINDOW_BUILD"
```

The first local verification reached the kernel replay with the SDK compiler missing from its process search path. The verifier now supplies the matching SDK binary directory to every child. The checked receipt comes from the subsequent successful run.
