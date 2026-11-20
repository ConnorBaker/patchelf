# RUNPATH replacement and a Nix store reference

The d8a8cf74 ordinary setter leaves an obsolete Nix dependency in a stripped, GNU-linked AArch64 DSO. The old RUNPATH is a real store path followed by `/path`. The requested `$ORIGIN/new` already exists separately as the SONAME. The setter reuses that text and the callable export still returns 42. Nix finds the old reference in the emitted file. Upstream 2b4b49d and the preceding eff4ee60 comparison both remove this reference when the export is disjoint. [Six source generators and actual ordinary commands](replay.py) · [All 28 joined file observations](results.json).

Nix receives the old store path as a candidate input reference and scans the NAR representation of the file for its 32-character hash part. The output reports membership of that reference. A second byte count distinguishes one occurrence from two. The scanner used the local built Nix library and did not register store outputs. [Nix scanner](https://github.com/NixOS/nix/blob/57b162a11bcf13902ab58d3303a0bfe0ac192b06/src/libstore/path-references.cc#L48) · [Search and fragment handling](https://github.com/NixOS/nix/blob/57b162a11bcf13902ab58d3303a0bfe0ac192b06/src/libstore/references.cc#L18).

| Retained use in the source | C++ and eff4 hash occurrences after SET | d8a8cf74 | After changing one free byte in the former path |
| --- | ---: | ---: | --- |
| Disjoint function `stub` | 0 | 1 | 0 |
| Function named `path`, a suffix | 1 | 1 | 0 |
| Function name starts at the second hash character | 1 | 1 | 0 |
| Function name starts at the first hash character | 1 | 1 | All 32 bytes belong to the retained name |
| Function name is the entire old path | 1 | 1 | All 32 bytes belong to the retained name |
| Disjoint function plus a separate copy of the hash in .rodata | 1 | 2 | 1 |

Each witness changes just one byte within the obsolete hash outside the linked export's CString. All four witness files retain the requested path and return 42. In the last-31 case exactly one hash character is available. For the independent copy, removing the designated obsolete occurrence succeeds while Nix still correctly reports the separate reference. When the linked function name itself includes all 32 characters, the referenced spelling requires the complete hash in the file. The nonempty suffix alone gives no general reason to preserve the preceding hash. Neither membership alone nor the total number of raw occurrences identifies the owner.

The path meaning, permitted writes, retained CStrings and desired removal of a designated obsolete reference are distinct observations. Choose the output satisfying them together. The public source-useful theorem and normal setter still need this property. Scope here is replacement of a present path. Upstream removal has different cleanup behavior. [Upstream replacement and removal](https://github.com/NixOS/patchelf/blob/2b4b49d36b62690860414dd127f567be4f1f3208/src/patchelf.cc#L1855).

Run `python3 replay.py UPSTREAM_EDITOR EFF4_EDITOR D8A8_EDITOR NIX_SCANNER OLD_STORE_PATH EMPTY_DIRECTORY` on native AArch64. Supply absolute paths. The scanner takes an emitted filename and candidate store basename and prints a line per found reference. The stores, SDKs, and editors used for these committed byte digests are identified by the source, tool and library comparisons above. Exact host hash used here was `wqgd8pbgnxrvjqhrywaqfvm0n4l08kp7`.

The source-backed string necessity result generalizes the full-hash examples to every infix of an actually decoded linked name. The scanner package pins the real Nix library and independently checks 28 emitted or original files plus five controls. [Lean theorem](../../nix-live-name-infix/README.md) · [Scanner and build instructions](scanner/README.md).

The 80713912 chooser corrected the short request on all six cases in both tag modes. Root rechecked each of the twelve outputs with Nix and the actual function. Growth exposed a moved copy missed by the same cleanup. A directly addressed application read exposed a limit of the declared name set. [Short outputs](short-successor.json) · [Moved pool](growing/README.md) · [Executing code observer](code-read/README.md).

A declared data export can also own the hash bytes. The normal joint comparator preserves the full exported interval in both path modes and removes the reference precisely on the tested last-31 source. [Native data and Nix controls](declared-data/README.md).
