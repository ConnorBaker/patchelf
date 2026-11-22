# Executable Lean package editor on upstream master

The current [grouped editor](spelling/shared-occurrences/README.md) includes the earlier editor documented below. Its standalone bundle requires only upstream master and includes the missing-spelling implementation. [Current source bundle](spelling/shared-occurrences/candidate.bundle)

Commit `72e1b44db9fe7845f3d7c37fd6c53e75268bafef` is a buildable research candidate with one parent, upstream patchelf `2b4b49d36b62690860414dd127f567be4f1f3208`. The bundle contains the complete Lean project, its existing native support and tests, and the strengthened print-and-SET regression. The C++ source tree has the same Git tree ID as upstream. A clean checkout fetched the pinned Lean CLI dependency, built with Lean 4.29.1 on AArch64 Linux and produced the same native executable as the separately assembled, proof-bound sources. The shipping integration remains at `03b09da90`. [Git bundle](candidate.bundle) · [Source, binary and suite identities](verification.json)

From this directory the following reproduces the source checkout and executable. The upstream commit is the bundle's only prerequisite.

```sh
bundle=$(realpath candidate.bundle)
git init lean-patchelf
cd lean-patchelf
git fetch --depth=1 https://github.com/NixOS/patchelf.git 2b4b49d36b62690860414dd127f567be4f1f3208
git fetch "$bundle" refs/heads/lean-package-editor
git switch --detach FETCH_HEAD
cd lean
lake build patchelf
.lake/build/bin/patchelf --version
```

The subsequent [new-spelling experiment](spelling/README.md) measures where the registered editor can realize previously missing linked spellings and records its source-proof obligations separately.

## What the implementation computes

A dependency replacement specifies what the runtime DYNAMIC and the section-linked DYNAMIC must read. A package using `CLI.runFlags` can also subscribe to values of particular original symbol-table rows. The file action derives candidate integer encodings from both string tables. Choosing an encoding is constrained by the bytes each subscribed object will actually read. In the GNU example, 224 and 456 both spell the requested names. The dependency-byte subscriber needs 200. Encoding 456 has low byte 200, so that subscriber selects 456. The ordinary shell request on the same file selects 224. [Choice and actual native outputs](../shared-native.json) · [Two elections of the dependency spellings](../observations.md)

The symbol interpreter takes a scalar-reading function. On the original and published bytes that function reads ELF fields. In the certificate it reads fields predicted by the permitted writes to the original. The row selection, interpretation of its defining section and construction of linked and mapped observations are shared. A cache deletion transports the original table ordinal, then the reader reopens the occurrence under the selected page sizes and loader roles. A subscribed definition that disappears can prevent the operation. A valid unrelated object above 4 GiB no longer prevents a low object's replacement in the tested file. [Shared implementation](../shared-object-reader/README.md) · [Independent published files and refusals](../selected-publication.log)

The two public implications cover separate original-file domains for stored replacement, one cache-free and one cache-erasing. Both construct bytes on which the actual file validator and readers establish the requested dependencies, retained versions and enrolled values. The cache-erasing clause also derives absence through the final runtime cache-note reader. After the input read succeeds, the actual registered file action reaches the real commit with those bytes. Its filesystem errors remain observable. On the final candidate, Main and these two proofs together reach 201 modules, 38,269 physical lines and 442 distinct project import edges. The command alone reaches 147 modules and 34,912 lines. All tracked Lean sources, including tests and Lake configuration, total 38,052 physical lines. [Both proofs and source restrictions](../shared-object-reader/uncached-publication/README.md) · [Separate comparison costs](../shared-object-reader/cost.json)

## Two ordinary CLI corrections

When an edit shortens the file, a LOAD can still require a suffix that the section encoder omitted. The restore operation now reaches its existing source-backed rule on these shortened outputs. That rule can copy the original bytes when matching old and new LOADs cover the missing file interval at the same virtual addresses. In the nonzero suffix control, adding a dependency used 11 bytes and preserved the remaining 501. A genuine BSS tail stayed memory-only. Removing one required byte from the source made the command refuse before publication. [Source rule and ablations](../shared-object-reader/print-set/owned-tail/README.md)

The bounded print change makes an original RPATH query followed by ordinary standalone SET compute the same complete edit as plain SET. Restoration alone passes the older live-path check. It can still leave different bytes in an RX LOAD depending on whether the caller also requested a print. The strengthened test requires a single original-path print and identical complete output for the repeated query. On this fixture the shared winner agrees with upstream and retains an inactive raw `/old` spelling. Whole-file elimination of obsolete path strings would require a distinct retention and cleanup contract. [Query order, warnings and byte comparison](../shared-object-reader/print-set/README.md) · [Strengthened test](../shared-object-reader/print-set/test.patch)

The combined native passed 65 upstream tests with nine skips, 90 repository tests with one skip, and 25 seeded checks with six skips. The strengthened CLI test also passed on the binary rebuilt from the bundle. The original package-file qualifier covers one changed numeric substitution under its table, version, note, data-layout and file-restoration conditions. General pool allocation, all upstream interactions and loader semantics remain open. [Named cases and skips](suite.json.gz) · [Native verification procedure](../native-review.py)

The binary rebuilt from the bundle also edited 42 installed Nix and Conda files. All 42 ADDs and 41 SETs succeeded. The remaining SET preserved the destination and returned the previous diagnostic. The prior native editor and this candidate agreed on status, stdout, stderr and whole output bytes for all 84 requests. The independent ELF reader rechecked the requested search path and retained NEEDED and SONAME values after each success. From private relocated directories, the edited Nix SQLite library returned 3053003 and the edited Conda zlib returned 1.3.2, matching their respective originals. [Installed-package results](installed.json.gz) · [Replay](installed.py)

## A feasible replacement outside the stored domain

On the GNU `strict` source, the two required names already agree at index 224, but its low byte changes a subscribed object. At index 456 the runtime spelling is present, the low byte is 200, and there is space to write the missing section-linked spelling. Independently writing that spelling and selecting 456 changes 14 bytes. The actual replacement-request checker, validator, linked/mapped subscription reader and relocated process all accept the result. The registered command on the original still refuses. This witnesses a feasible output outside its stored chooser.

One change to the original distinguishes storage capacity from permission to use it. Make the existing RUNPATH point to 456. Before the write the linked reader sees an empty RUNPATH there. Afterwards it sees `libother.so:x`, while the runtime RUNPATH and both subscribed low bytes agree. The dependency checker still accepts and the relocated process still returns 11. Any expanded writer promising retained search paths needs their independently elected readings in its contract. [Construction and both output readings](missing-spelling.py) · [Actual checks and hashes](missing-spelling.log)
