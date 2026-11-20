# Regular ELF contents and Nix's NAR reference scan

For the six **resolved regular files** in the installed CLI/library experiment, the original Nix scanner, a captured-NAR scan, a direct raw-byte scan and fixed 32-byte candidate membership return the same reference set. This connects the raw cleanup observation to that actual application operation. It does not make global reference removal compatible with independently retained copies. [Existing application distinction](../README.md) · [Independent retained copies](../independent-occurrences/README.md).

The qualification matters: the lab's `cli/source` and `lib/source` entries are symlinks. Nix serializes their target **pathnames**, while Python `read_bytes()` follows them into ELF contents. A real control finds the `llaxmad…` dependency in the followed CLI ELF and not in that symlink's NAR. The equivalence therefore requires a regular entry or explicitly resolved regular pathname. `stat()` alone follows symlinks and is insufficient. [Counterexample](symlink.json).

## Actual source and bounded law

Pinned Nix source is `57b162a11bcf13902ab58d3303a0bfe0ac192b06`. `src/libstore/path-references.cc:scanForReferences` constructs a `PathRefScanSink`, tees it with the supplied sink, and calls `dumpPath`. The scan uses only the candidate's 32-byte hash, not a store prefix or basename suffix. `src/libstore/references.cc:search` examines all potential valid-base32 starts; an invalid byte permits skipping only starts whose windows contain it. Its sink scans each fragment and the previous tail concatenated with the new head, retaining up to 32 bytes across calls. This is source inspection plus actual implementation replay, not a formal verification of C++.

`src/libutil/archive.cc:NarWriter::regular` emits the fixed regular-file framing, optional executable marker, an eight-byte little-endian content length, exact file bytes, padding and the closing token. `serialise.cc:writePadding/writeString` and `serialise.hh:operator<<(uint64_t)` provide the encoding. Complete source and library hashes are in [nix-pins.json](nix-pins.json); `git show 57b162a:src/libstore/references.cc` and the other named files recover the inspected source. The already-built shared libraries are pinned separately. No fresh Nix build or formal source/binary correspondence is claimed.

[Framing.lean](Framing.lean) proves a modest generic law using only Lean Std and existing `List.prefix_cons_iff`, `List.cons_prefix_cons`, `List.infix_cons_iff` and append/infix lemmas. A candidate avoiding delimiter bytes occurs in `left ++ d :: (body ++ e :: right)` exactly when it occurs in `body`, provided it does not occur in the two outer fragments. The 47-line proof has only `propext` and `Quot.sound`.

For these files (all below 2^56 bytes), the NAR prefix's last length byte is zero. The suffix begins with zero padding or the byte 1 from the closing token's length, neither a Nix base32 character. The actual framing has no 32-byte base32 run: its measured longest prefix run is six. Thus every valid 32-byte candidate satisfies the law's framing conditions. The comparison independently reconstructs and checks the **complete actual captured NAR**, not merely an expected content offset. The generic Lean theorem does not prove the C++ scanner or NAR emitter correct.

## Evidence and replay

[installed.json](installed.json) records six source/local/normal files, their immutable contents, entry/resolved paths, NAR hashes, bounds and reference sets. Candidate hashes are unique and shared across each family's before/after cases. The regular-file checker follows the entry explicitly, verifies `lstat` regular at the resolved path, compares all four readings and checks input bytes remain unchanged. [stream.json.gz](stream.json.gz) records 126 actual implementation controls: nine bodies, executable/nonexecutable framing, and fragment widths 1, 2, 7, 31, 32, 33 and 65536. They include an exact-end candidate, a 31-byte near miss, a non-base32 corruption and a length-48 framing control. These cover tested boundaries; they are not an all-fragment C++ theorem.

Build only the 17-line additive driver against an existing coherent local Nix build, using its real compile flags:

```sh
python3 build.py --nix-build /path/to/nix/build --cxx /path/to/g++ \
  --boost-include /path/to/boost/include --out /new/driver-build
python3 compare.py --inputs /path/to/installed-experiment \
  --frame /new/driver-build/frame --scanner /path/to/original/scan --out /new/regular-results
python3 stream.py --frame /new/driver-build/frame --out /new/stream-results
python3 counter.py --entry /path/to/installed-experiment/cli/source \
  --frame /new/driver-build/frame --reference llaxmad0fxwg9a2izaw7bid76lnrnqcl-candidate \
  --out /new/symlink-results
/path/to/lean-4.29.1/bin/lean Framing.lean
```

The installed experiment has `cli` and `lib` directories containing `source`, `local` and `normal`. The original scanner's portable build and pinned shared-library scope are recorded in the [scanner packet](../../../runtime-path-stop/nix-path-cleanup/scanner/README.md). If its location changes, use the existing `scan.cc` driver calling `scanForReferences(NullSink, file, candidates)`; it must use the same libraries for this matched comparison.

This is additive evidence: zero production edits or retirement, no normal ELF executable build, and no new whole Nix build. Counts are 47 Lean proof lines plus the separately charged C++/Python drivers. Failed proof and harness attempts are preserved in [incidents.txt](incidents.txt); repaired receipts do not retrospectively make them passing results. Directories, symlinks, concurrent file mutation and arbitrary archive formats are outside the regular-file equivalence. Nix's separate `scanForReferencesDeep` uses a different raw-file traversal and is not the command tested here.

## Connection to the actual raw query

The optional 13-line [RawBridge.lean](RawBridge.lean) imports the raw owner's unchanged `ReferenceCover` and proves `raw_query_framing`: for an exact 32-byte key and the stated framed byte decomposition/boundaries, the actual `NixReference.query` returns true on the NAR exactly when it returns true on the raw file. It consumes the existing `query_iff_infix` theorem; it does not introduce another scanner. [Compiled standard-axiom audit](bridge.log).

This bridge charges the imported raw proof's **456 existing lines across four sources**, plus its production imports, separately from the 47-line framing law. No whole-cone reduction is asserted. [Exact raw-source identities](raw-imports.json). With that separately frozen coherent raw proof artifact directory and its coherent product imports:

```sh
/path/to/lean Framing.lean -o Framing.olean
LEAN_PATH=.:/path/to/frozen-raw-proof:/path/to/product-imports:/path/to/Cli-imports \
  /path/to/lean RawBridge.lean
```

The source hash checks and inherited artifact consistency remain the raw package owner's responsibility; no second raw closure was compiled for this bridge. The explicit NAR shape premise is a serialization fact, verified for the captured command bytes in the replay, not a proposed eligibility predicate for the ELF writer. Scanner correctness, serialization correctness and writer source-usefulness remain distinct obligations.
