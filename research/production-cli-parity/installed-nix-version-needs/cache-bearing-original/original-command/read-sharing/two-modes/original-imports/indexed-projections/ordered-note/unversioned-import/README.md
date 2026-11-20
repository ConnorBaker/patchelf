# An unversioned PLT import in the fitting source planner

The consumer links against a separate unversioned provider through its ordinary PLT. The native call returns 42. In all ten roles elected by the pinned AArch64 ELF reader, the JMPREL symbol bound is positive and the list of uses passed to the version observer is empty. On each role the actual `rawStep` succeeds. With an empty erase schedule on the same bytes, the historical `stepFrom` fails with `expected one ambiguous VERSYM`.

The points where the table is consulted explain the result. `View.runtimeNameCounts64` computes symbol bounds from relocation records, collecting version uses only when it finds a `DT_VERSYM` tag. Consequently `roleImports` takes its empty-use branch on this input. Reading only its nonempty branch would incorrectly predict a production import-reader failure. The source planner tries to select the absent table before it reaches the conditional in `versionStep`. This is a source-domain exclusion at the fitting stage. These two small libraries have no Nix cache note and do not demonstrate whole-command admission. The native lookup also has a path for an absent version table. [glibc PLT lookup](https://codebrowser.dev/glibc/glibc/elf/dl-runtime.c.html#69)

Run `python3 replay.py --lean PATH_TO_LEAN --lean-path FROZEN_BASE_LIB` on AArch64 Linux with a C compiler, GNU readelf, glibc and the full-fitting 4.29.1 build. The driver links both DSOs in a temporary directory and checks the actual relocation, dependency, absence of VERSYM, native return value and all elected Lean roles. [Probe](UnversionedImport.lean) · [Frozen build](../full-fitting/README.md)

## Cache-bearing command comparison

Both the pinned upstream C++ editor and the pinned native Lean editor built a loader-visible Nix cache on this DSO. Each editor then set `.` on each cached source, in ordinary and forced mode. All eight outputs contain the requested RUNPATH or RPATH, remove the cache note, retain the unversioned dependency and return 42 from a fresh loader process. On the upstream-produced input the two editors agree byte-for-byte in each mode. On the Lean-produced input they differ in 81 bytes, all in the program-header table. Both outputs contain the same multiset of full program-header rows in different orders. ELF consumers can observe row order. The native result establishes the exercised provider lookup on this input.

Run `python3 -B compare_cache.py --repo PATCHELF_CHECKOUT --lean-editor PINNED_NATIVE_PATCHELF`. It builds upstream directly from the three source blobs at its pinned commit and checks the Lean binary digest, unchanged source hashes, all eight mode/cache/loader outcomes and differences between emitted headers. This exercises the actual editors independently of research planner admission. [Source and output digests](native-comparison.json) · [Upstream source](https://github.com/NixOS/patchelf/blob/2b4b49d36b62690860414dd127f567be4f1f3208/src/patchelf.cc)


## Obsolete and still-live path bytes

The original `$ORIGIN` appears at offsets 684 and 131108 in the Lean-cached DSO. With the request `.`, each non-NUL byte at the first location changes. With the request `$`, the first byte is both an old byte and the complete new search path. The request `$O` must preserve the first two bytes. Each case runs with byte-identical provider copies at the three possible search locations. The fresh Linux process resolves the exported function, finds its code address in the process mappings and checks the mapped file’s device and inode against the expected provider in `.`, `$` or `$O`. The former cache payload reads as zeros in every output. All six ordinary and forced results return 42. These observations concern final files. They do not attribute an individual byte to a particular intermediate write.

Run `python3 cleanup_prefix.py FIXTURE_DIRECTORY PINNED_LEAN_EDITOR` using the five fixtures exported by compare_cache.py. [Replay code](cleanup_prefix.py) · [Six output hashes and byte windows](cleanup-prefix.txt)

## What retains an unversioned import

Two independently compiled consumers load the same provider, list the same dynamic symbol names and publish the same search path. Their tables of function pointers intentionally select the two imported functions in opposite orders. Calling the two entries gives 41 then 42 on one file and 42 then 41 on the other. The real version guard accepts this pair. The relocation reader distinguishes them, and the complete elected path check rejects the pair at that reader. This identifies a separate necessary observation for this example. Removing an unneeded VERSYM lookup from version processing still requires keeping the relocation check in the caller. The pair comes from compiling two C programs and is outside the demonstrated output family of the fitting writer.

Run `python3 import_order.py LEAN_BINARY COMPILED_LIBRARY_DIRECTORY` on the reference host. [Source and native calls](import_order.py) · [Actual Lean observers](ImportOrder.lean)
