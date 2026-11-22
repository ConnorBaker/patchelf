# When a typed ELF layout predicts the restored activation

On the installed AArch64 libz, the compact and separate LOAD layouts both predict their actual program table, section directory, 4 KiB activation and PHT file origin, for either Linux main or glibc opened. For stock libz, the two predictions disagree on the eight original BSS bytes. The compact one correctly predicts ASCII digits instead of the required zeros. The separate layout predicts the retained zeros. The distinction matters because libz's finalizer reads the low bit of the first byte. [Original and emitted process observations](../README.md) · [Reached command and upstream source study](../../../../typed-add/README.md)

**Source implication.** `ZeroForecast.qualifiesWorld src old proposal mode` returns a proposed view, layer sequence and origin with the following kernel-checked consequences:

1. The actual `FileTrailer.restore src old (FileTrailer.split src old) (encodeBody proposal)` succeeds.
2. A fresh `LoadTail.world` on those bytes returns that exact view, layer sequence and PHT origin.
3. For every virtual address, the freshly activated `LoadTail.point` equals `ZeroForecast.planPoint` on the proposed layout, including errors. Thus any successful equality between an original point and its source-side prediction gives the corresponding equality on the restored bytes.

The inputs are an original file and its interpreted ELF, a typed layout and its activation mode. The caller supplies the proposal. The experiment below obtains the original from the actual parser, computes both proposals from the real ADD request and checks each result against the respective existing product placement. The source theorem addresses the observation downstream of that choice. Selecting an appropriate edit, preserving all ADD/SONAME/RUNPATH observations and successful file publication are separate obligations. [Source and proof](RestoredWorld.lean) · [Actual command comparator and alias counterexample](../selector-review.md)

## Which resources establish correspondence?

- The proposed ELF's existing layout check succeeds, the declared write regions are disjoint, and its typed DYNAMIC and string size agree. Three existing `ByteRoundtrip` window theorems then recover the exact serialized ELF header, full program table and full section directory at their actual file positions. Their `syncDtStrszInFile` and layout normalization hypotheses follow from the proposed tree. [Tables.encoded](RestoredWorld.lean)
- The executable source qualifier checks the serialized ELF64 little-endian header fields, counts and table offsets against the typed arrays. The projected `viewTables` interprets those same bytes. A row proof translates from each bounded relative table offset to the actual absolute file offset using `Schema.locate_offset`, `Span.read_bytes` and the SDK's `List.forIn'_congr`. Every program field is covered, including memory size. Equality across `activeWorlds` follows by mapping equal rows on the elected program range. The predicted view and page election run once in the qualifier. [Table, row and activation proofs](RestoredWorld.lean)
- The original split must have its full length and no populated holes. The encoded size must exceed the original length. These checks use only the original and proposed typed geometry. They select the actual restoration branch that returns the proposed body. The proof never needs a new file parse or successful emitted validator as an eligibility predicate. This profile excludes safe enlarging/appending restorations as well as unsafe ones. [Original restore branch](RestoredWorld.lean) · [A trailer newly visible to Linux after restoration](../restored-eof.json)

## Attempts to refute the result

| Source or proposed layout | Predicted and actual outcome |
|---|---|
| Installed stock libz, requested package or duplicate libc | Both layouts qualify in both modes. The actual compact and separate ADD placements match the corresponding archived outputs on both requests. |
| Original debug link moved, former eight bytes zero | Both layouts qualify in both modes; the compact result has the required zeros and is 448 bytes smaller. |
| Former location contains 0x41 or 0x42 | Both original whole-file sizes remain 133,272, but each has a populated hole at [131232, 131284). Both qualifiers refuse. Actual compact restoration appends 52 bytes. Separate restoration changes the body at equal length. Both fresh geometries continue to match the predictions in this corpus. |
| Move only the prospective debug-link payload to program table +56 | The projected and freshly read worlds still succeed in both modes and the file length stays fixed. The actual PHT bytes and full observation tuple differ. The geometry proof refuses this overlap. |
| Same physical overlap, use the exact prospective 52 PHT bytes as the payload | Fresh PHT bytes and both observed tuples now agree; the geometry proof still refuses. This establishes that disjointness is sufficient and can be stronger than the observed equality. This mutation changes debug-link data and supplies no general package-success example. |

The last two rows deliberately alter the proposed layout of a genuine original. They do not occur in the tested ordinary writer. For the three unmodified source/request pairs that qualify there are twelve certified layout/mode outcomes. The dataset records all five original/request pairs, the three proposal variants, two layouts and two modes. Every genuine compact and separate restored image matched a complete, previously recorded product output. [Observed worlds, digests and complete binding ledger](bindings.json.gz) · [Control code](Controls.lean)

A second counterexample preserves the entire previewed view, both layer lists and PHT origins while restoration appends 0x35 at an earlier file-end boundary. Linux now exposes that byte where the raw body supplied zero; glibc continues supplying zero. Equality of all the metadata does not by itself imply equality of the activated byte. The `qualifiesWorld` result retains the original full-body and empty-populated-hole conditions until the restoration footprint can be derived for the actual enrolled addresses. [Direct restoration and process measurements](../restored-eof.json)

## Measured cost and decision

| Proof or command roots, 7558 | Modules | Physical Lean lines | Distinct module imports |
|---|---:|---:|---:|
| Forecast | 30 | 13,884 | 60 |
| Restored-world theorem | 45 | 17,684 | 96 |
| Unchanged ordinary Main | 147 | 34,830 | 347 |
| Main plus Forecast | 150 | 34,993 | 353 |
| Main plus restored-world theorem | 154 | 37,331 | 365 |

The matched increment over Main plus Forecast is 2,338 lines. It consists of this 231-line optional theorem and qualifier, 1,988 lines of existing product proof in `ByteRoundtrip`, and 119 lines of its two existing tactic modules. The control driver adds 42 lines outside that proof. The ledger keeps repeated compiler imports for ordinary/meta bindings. The four additional modules in the joined comparison add no production runtime code. The kernel and axiom audit cover 143 owned declarations across the existing forecast and new proof, with only the three standard axioms. [Counts and source/facet bindings](bindings.json.gz)

Keep this proof as a scoped design comparison. The +17 prewrite selector chose unnecessarily large files on two real alias edits. The +53 variant rescued stock SONAME and matched the other 41 ordinary outcomes. The one-line post-emission variant rescued four SONAME cases while preserving the other ten SONAME outcomes. This proof supplies actual source meaning for one useful family but retires none of the competing layout, repair or command machinery. [Matched source/runtime and public-command comparison](../selector-review.md)

Replay uses the authenticated 7558 combined source and compiler prefix, the matching 4.29.1 SDK, the product Git repository, and the stock libz with SHA-256 beginning `52a1d5c0`.

```sh
python3 replay.py --sdk "$SDK/bin" --donor "$PREFIX_7558" --repo "$PRODUCT_REPO" --libz "$LIBZ"
```

The replay independently binds all 147 inherited module facets, compiles the three additional product proof modules from Git, compiles the forecast, restored-world module and controls, kernel-checks the endpoint and compares all recorded outcomes. Temporary compilation and input/output images are automatically removed. [Replay](replay.py)
