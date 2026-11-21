# Select a requested RPATH using tag words alone

`PackageRpath.restricted` characterizes the solutions when a realization may change any subset of active RUNPATH tag words to RPATH while keeping positions and payloads. Selection uses the existing `SelectedPath.active` and `ShrinkPath.occurrences`. Any remaining RUNPATH wins. After converting them all, the last original path occurrence supplies the spelling. Consequently the requested effective RPATH is attainable exactly when that occurrence has the requested spelling. Every solution changes every original RUNPATH. Marking a different tag is inert. Duplicates count by position, including duplicate spellings. `Action.writtenWords` proves that the executable emits precisely as many tag words as there are RUNPATH occurrences.

This minimum is for the requested mode and text in this tag-only family. An external provider directory may miss, or an already resident object may answer, even without changing a tag. Removing an occurrence, changing a string index, or changing a consumer's environment gives a different realization family.

## Original resources and returned bytes

`PackageRpath.Action.fromOriginal` starts with successful original table and pool acquisition, the final spelling, a write license, and scalar-field coverage at the coordinates of the original active rows and terminator. `original` calls the shared `RetagPackage.acquire` with zero assignments and unchanged rows. `Licensed` and `prefix?` check only original bytes and the proposed tag words. They require readable extents, original or assigned field values, and compatibility with the retained header and pool windows. Application computes one word list and calls the existing `StoredNeeded.emit` once. Its implementation may perform multiple internal copies.

For every such source the actual constructor returns the exact bytes of that emission. Its `Meaning` proves that fresh PT and SHT readers return the ordered original four-tag value with only RUNPATH tags promoted, and select exactly the requested RPATH. `repaired` transports the original two STRTAB coordinates and the scalar prefix. `PackageRpath.tag_refs` in Decode.lean derives both name results from the original pools. The code uses the historical `filterMapM_natural` proof from the MIPS natural-readback TagLaw, specialized to this promotion and to the current `readRefs`. The ordinary constructor never checks a candidate buffer to establish applicability. The independent test driver reopens the written destination afterward.

The profile requires a single elected DYNAMIC from each program and section directory, a common start for their file-backed row arrays, and equal original ordered values for NEEDED, SONAME, RPATH and RUNPATH. The pools may be backed at different positions if their decoded values agree. Preserving each reader's own NEEDED sequence could also be meaningful on a file with different source sequences. Distinct table origins or unequal source values are outside this sufficient source qualification. The endpoint certifies these two readers; the actual provider checks below exercise specific fresh processes. This research package operation adds no flag, full-image validation theorem, or native code.

## Moved Nix Bash

Starting from the pinned installed Bash 5.3.20, the driver duplicates its RUNPATH using an unused row, then uses the ordinary 027b editor to set the last occurrence to `$ORIGIN/../lib`. The 1,210,528-byte source has RUNPATH(store), RUNPATH(local). The new operation assigns two 8-byte tag fields at offsets 1,043,128 and 1,043,560. Exactly two bytes differ. Every other active tag, every numeric payload, and the entire residual suffix agree on this file.

| Operation on that source | Original-order active path rows | SHA-256 prefix | Clean / competing provider directory |
|---|---|---|---|
| One ordinary FORCE | RUNPATH(store), RPATH(local) | 257688c6 | store / competing |
| Certified tag-only edit | RPATH(store), RPATH(local) | ef959fdc | moved private / moved private |
| Two ordinary FORCE calls | RPATH(local), RPATH(local) | 0d0e8bf9 | moved private / moved private |
| Remove, then force SET | RPATH(local) | dbc48469 | moved private / moved private |

Each result ran the moved Bash. Fresh loader traces independently resolved both libdl.so.2 and libc.so.6. The test copies the providers into separate actual directories and compares resolved paths. The unchanged interpreter is outside the provider comparison. A no-path source and RUNPATH(local) followed by RPATH(store) both refuse before test publication; existing sentinels survive. The already-good two-RPATH source returns its original bytes.

## Reproduction and cost

Use the pinned Lean 4.29.1 SDK bin directory, the bound 912e9c71 populated source and olean directory, the research repository, the recorded Nix installation, and the decompressed 027b native (SHA-256 24c5d45c323c4708c37ae4f0d29211352d25c00e5406c436d95a7b0a8ee3e768). Run `python3 replay.py --sdk SDK_BIN --lower INPUT --repo RESEARCH --editor EDITOR`. The runner verifies product source and compiler interface hashes, builds research leaves in a new temporary directory, checks kernels and actual import edges, and compares fresh output against guest.json. The generic reader proofs are pinned at 2be342edb. No native build is needed.

| Strict source closure | Modules | Physical lines | Direct project imports |
|---|---:|---:|---:|
| Shared original acquisition and readback | 20 | 4,504 | 22 |
| Initial constructor with projected-name test | 22 | 4,610 | 25 |
| Source-derived constructor and success | 24 | 4,720 | 29 |
| Same plus word-count theorem | 25 | 4,736 | 30 |

The extra 110 lines over the initial trial discharge the name projections and expose original-resource success. The measured change is a stronger source contract, with an increase in proof size. The 14-line independent publication/test driver and guest harness are outside the certificate closure.
