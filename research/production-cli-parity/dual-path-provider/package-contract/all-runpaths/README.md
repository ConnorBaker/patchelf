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

From a checkout containing this packet, set `SDK_BIN` to the bin directory of the recorded aarch64 Linux Lean 4.29.1 SDK. The default runner needs only Git and that SDK to rebuild the transformation. It materializes exactly 17 product modules from 912e9c71. If that commit is unavailable it uses the byte-identical sources at 229ce6249 on the integration branch, checking each hash before compiling. The eight certificate modules use pinned sources from this packet and 2be342edb on the research branch. The runner verifies all 25 source/interface pairs and all 30 direct project imports. An existing matching source and interface prefix can be supplied with `--lower DIR`.

To request a particular RPATH on a copy, run the following from the packet directory. The copy retains the executable mode. Set `REQUEST` to the spelling of the final original path occurrence, including any literal dollar sign.

```sh
REQUEST='$ORIGIN/../lib'
cp -p "$INPUT" ./program.retagged
chmod u+w ./program.retagged
python3 replay.py --sdk "$SDK_BIN" --apply "$INPUT" "$REQUEST" ./program.retagged
```

The operation checks original resources and writes the destination only after construction succeeds. This command changes tags and cannot create the requested spelling. Scripts should check the exit status. Source, request and destination are separate arguments. Temporary compiler outputs are removed automatically.

To reproduce the recorded Bash and provider experiment, the machine also needs the pinned Nix Bash installation, its providers, and the 027b editor. The replay accepts the executable or its zstd archive; compressed archives additionally require `zstd`. The decompressed editor must have SHA-256 `24c5d45c323c4708c37ae4f0d29211352d25c00e5406c436d95a7b0a8ee3e768`.

```sh
python3 replay.py --sdk "$SDK_BIN" --editor "$EDITOR_ARCHIVE"
```

Seven original product interfaces were compiled with the normal package identity `patchelf` and module mode enabled. The other ten were compiled by direct Lean invocation. For example, the same Layout.lean produces SHA-256 `1127121882941a99172576534fde1120b027f13255140b79971338eaa8947fe0` directly and the recorded `1bf8817f49b8eeeaa06213c19eb975859d9452b4f651aeaf5c39a2c9d301f9d0` with package setup. The runner supplies the recovered per-module setup and requires the historical digest for every interface in both fast and cold modes. No native build or Cli package is used.

Replay of b152680f3 from a clean sparse research checkout with no inherited LEAN_PATH and no prebuilt lower reproduced guest.json using the permanent 027b archive. The working tree stayed clean. A separate `--apply` invocation using the verified `--lower` fast path operated on a writable copy of the original Nix Bash, keeping its original store search spelling. The only different byte converted its single RUNPATH tag to RPATH; the 1,178,480-byte result had SHA-256 `7f02f9303f5513321e032a320424e00d94515ad1a91567a8aebf0ec8a290f7f8` and printed Bash version 5.3.20(1)-release. The earlier duplicate-path experiment exercises the local `$ORIGIN` spelling.

| Strict source closure | Modules | Physical lines | Direct project imports |
|---|---:|---:|---:|
| Shared original acquisition and readback | 20 | 4,504 | 22 |
| Initial constructor with projected-name test | 22 | 4,610 | 25 |
| Source-derived constructor and success | 24 | 4,720 | 29 |
| Same plus word-count theorem | 25 | 4,736 | 30 |

The extra 110 lines over the initial trial discharge the name projections and expose original-resource success. The measured change is a stronger source contract, with an increase in proof size. The 14-line independent publication/test driver and guest harness are outside the certificate closure.
