# Version-need layout preservation

`7086083c` repairs an ordinary packaging failure on installed Nix 2.36.0pre.
The typed adapter decoded relative Verneed/Vernaux chains, then concatenated
headers and auxiliaries without changing their relative pointers. Nix's
parent headers precede its auxiliaries. An unrelated RUNPATH edit therefore
replaced later parent headers with auxiliary records. This was a serialization
error, not a dependency search-path error.

`Adapter.writeVerneedInto` emits each record at its declared cumulative relative
position into the original section bytes. Padding and other unvisited bytes
remain. The source byte layer is still the serialization template. No
canonical/interleaved layout is required.

`direct.json` records the exact scoped source/artifacts and two extracted actual
Nix tables (448/560 bytes). `Check.lean` proves nothing symbolically: it executes
original decode/re-encode identity and a changed-provider-index roundtrip.
Independent byte comparison confirms only the actual filename fields changed.
The four fresh Adapter facets are required together; the failed mixed-facet
development run remains disclosed. These are scoped interpreter checks, not a
source-reverse-certified final executable.

The portable public regression is
[`67-cli-verneed-layout.sh`](../../../lean/tests/cases/67-cli-verneed-layout.sh).
It builds real versioned providers, reorganizes their dependent's existing
64-byte table into contiguous parents followed by auxiliaries, then exercises
fitting/growing RUNPATH edits and provider renaming through the ordinary CLI and
native loading. Pinned C++ passes; `c49d2ae8` fails on the first unrelated edit.
Final integrated native and installed-Nix checks are owned by the independent
suite/build agents and must be recorded against their final source.

For unchanged decoded input, the source-useful identity requires each reached
16-byte header/auxiliary record to fit the original input. Overlaps and gaps
are allowed when those records retain their source values. Arbitrary newly
constructed typed chains, pointer changes, conflicting overlapping changed
fields, and out-of-bounds synthetic inputs have no claimed partial-inverse or
validity guarantee. The production operation currently changes version provider
names, not the shape of these chains. Symbolic identity and changed-field frame
proofs are a separate source-bound supplement, not inferred from these tests.
