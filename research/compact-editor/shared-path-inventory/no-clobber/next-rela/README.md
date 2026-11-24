# Can a shared RPATH grow in place?

On the official GNU shared-rpath DSO, yes. The string table has 103 bytes and symbol spellings occupy all 103. Its predecessor ends at the pool start. One unclaimed byte separates its end from the active 192-byte RELA table. The short replacement still needs ten bytes with its terminator. Moving RELA into readable LOAD alignment padding lets the original, shared string remain at its virtual address while an appended string becomes RUNPATH. The executable Lean placement passes all three official edits. A running process with a second reader refutes adopting it as the default. [Original inventory](../../README.md) · [Official script](../../../../../tests/shared-rpath.sh) · [Actual two-reader process](observed.txt)

Upstream reads the flag in one place during ELF rewriting. Before publishing replacement sections, the ordinary writer fills their original file extents with Z, excluding NOBITS. The flag suppresses that fill. Necessary writes can subsequently occupy original storage. Independently, the path editor taints an unshared old string with X. It counts references by terminator address, so an interior suffix counts too. The selected Lean editor retires the free prefix before the first live suffix. The difference is observable by Nix. [Upstream Z](https://github.com/NixOS/patchelf/blob/2b4b49d36b62690860414dd127f567be4f1f3208/src/patchelf.cc#L712-L730) · [Upstream X](https://github.com/NixOS/patchelf/blob/2b4b49d36b62690860414dd127f567be4f1f3208/src/patchelf.cc#L1904-L1940) · [Selected path retirement](../../../../../editor/Editor/Dynamic.lean)

| Ordinary command | (symbol lines, eight-X lines) after long, short, long→longer | Private path bytes after long | Private RELA bytes after long |
|---|---|---|---|
| Upstream bare | (3,0), (3,0), (3,1) | 14 Zs | original |
| Upstream with flag | (4,0), (4,0), (5,2) | original | original |
| Selected Lean, bare | (4,0), (4,0), (4,1) | original | original |
| Optional pool erasure, bare | (3,0), (3,0), (3,1) | 14 Zs | original |
| Optional pool erasure, with flag | (4,0), (4,0), (4,1) | original | original |
| Adjoining RELA move, bare | (3,0), (3,0), (3,1) | original | big_rpath_that |

The two private getters use AArch64 ADRP/ADD. Their linker symbols are stripped. Before the edit they select the terminated string a_symbol_name and the 14 bytes starting at 0x3b8. The neighboring placement keeps the pool at 0x330 and moves RELA to 0x6e8, preserving the entire active relocation array. The process's second getter continues to select 0x3b8. Giving just this original relocation interval an independent STT_OBJECT makes the same native choose the previous pool-move alternative. It keeps RELA at 0x3b8, moves the pool to 0x6e8, and preserves both original readings. Giving the *path* bytes an STT_OBJECT protects them in the optional-erasure prototype. A private getter without this declaration reads Z. The bare upstream edit also changes that declared object's bytes to Z. [Fixture and assertions](consumers.py) · [Declared and private path observations](compare.py) · [Effective coordinates](observed.txt)

Both alternatives pass the unmodified official script where selected 18b26c364 fails. For each of six command profiles, crossing bare and print with the four no-sort/force-RPATH choices gave identical emitted bytes within each print pair, empty stderr, the expected original stdout, and the expected final dynamic tag. Only the erasure trial implements the no-clobber parser arm. That arm changes the existing search-path family only. [Exact official input and ordinary argv controls](official.py) · [Results](observed.txt)

## Store references and relocated binding

Each original GNU DSO imports the Nix zlib's zlibVersion. In the second, GNU ld shares the last component of its RPATH with the dynamic symbol a_symbol_name. The test checks their terminator addresses. After setting a longer $ORIGIN pathname, the independent glibc consumer with eager binding returned relocated-61 and dladdr named the new provider for every profile. Source calls returned 1.3.1. The stock Nix 2.35.6 scanner on each file's NAR reported the original zlib hash in both sources. It disappeared from every unshared output. On the shared-terminator source, bare upstream retained the hash once, with the flag twice, and all four Lean profiles dropped it. The scanner returns the eligible reference set. Multiplicities come from the independent raw file offsets. The negative eligible hash was always absent. The optional section fill alone cannot encode this distinction. [Counting, NAR and actual provider checks](consumers.py) · [Original and final results](observed.txt) · [Nix NAR traversal](https://github.com/NixOS/nix/blob/4c9c2490ff10c6fc30f9675273af989569cf37da/src/libstore/path-references.cc#L20-L57)

## Cost and design decision

The selected command has 3,336 physical Lean lines and 4,403 with its 18 named proofs (17 distinct roots), plus 66 C and 16 Lake. Optional post-edit erasure adds 17 net ordinary lines (3,353). It operates after the existing success certificate. Its ordinary output may violate the original-location path window certified on the intermediate. The adjoining candidate adds 33 (3,369) and reuses readableTail?, placement observations and section-symbol transport. Its existing-pool-only path cannot replace the fallback used by the declared RELA reader. Holding prior proof texts fixed gives arithmetic unions of 4,420 and 4,436. Neither number buys a matching complete public guarantee. The adjoining trial rebuilt DynamicPrefixProof, TerminalRow and FirstProvider with Lean 4.36.0-rc2, including the existing StringPool deprecation warnings. We did not transport all release roots or run the full suite on either rejected trial. [Ordinary erasure and argv change](erase.patch) · [Executable neighboring allocation](neighbor.patch) · [Selected denominator](../../../../current-plan.json)

Keep the selected default for these two proposed changes. The package observations distinguish active string bindings, execution through relocated dependencies, original-address contents and the set of eligible NAR references. The constructive resources for keeping this pool in place include a destination for the active RELA bytes and permission to change every overlapping byte at their original addresses. On the observed private-RELA source those bytes are demanded at different values by the two operations. Changing only the registration makes an existing alternative satisfy both readers.

## Reproduce

Use AArch64 GNU ld.bfd, GCC 13.3/glibc, Python 3, native Lean 4.36.0-rc2 and the Nix scanner built as in the [editor instructions](../../../../../editor/README.md#replaying-the-nix-store-reference-check). Set NIX_SCANNER to that program and ZLIB to the Nix 1.3.1 provider if necessary. The verified fixed upstream fixture has SHA-256 bfb2742116f67b71ee1ecbbcd1af9902220736dc4584e39096ed37125a330e13. Both patches are relative to the repository root at 18b26c3642f3080770eb446515201fa425719737. The probes use private writable copies.

~~~sh
export PROJECT_ROOT="$PWD"
p="$PROJECT_ROOT/research/compact-editor/shared-path-inventory/no-clobber/next-rela"
export TMP_REVIEW="$(mktemp -d)"
trap 'rm -rf "$TMP_REVIEW"' EXIT
export PYTHONPATH="$PROJECT_ROOT/editor/tests"
python3 -Bc 'from comparison import upstream; import os; from pathlib import Path; upstream(Path(os.environ["TMP_REVIEW"]))'
git archive 18b26c364 editor | tar -xC "$TMP_REVIEW"
(cd "$TMP_REVIEW/editor" && lake build patchelf)
export SELECTED="$TMP_REVIEW/baseline-native"
cp "$TMP_REVIEW/editor/.lake/build/bin/patchelf" "$SELECTED"
(cd "$TMP_REVIEW" && patch -p1 < "$p/erase.patch")
(cd "$TMP_REVIEW/editor" && lake build patchelf)
cp "$TMP_REVIEW/editor/.lake/build/bin/patchelf" "$TMP_REVIEW/erase-native"
(cd "$TMP_REVIEW" && patch -R -p1 < "$p/erase.patch" && patch -p1 < "$p/neighbor.patch")
(cd "$TMP_REVIEW/editor" && lake build patchelf Editor.DynamicPrefixProof Editor.TerminalRow Editor.SearchPath.FirstProvider)
python3 -B "$p/compare.py"
python3 -B "$p/official.py"
python3 -B "$p/consumers.py"
~~~

| Measured executable | SHA-256 |
|---|---|
| Selected | b75db648d92d36defec6c990f74a05c3441ebaad5a3bb00725ed4ab41120e03a |
| Erasure | 5323e473779919fb5522a69ca461bc6d7cb7371d7f1485fdd024f23ed34b47be |
| Adjoining | ba0bef8e7107e325d2c57b4725b1787dd8962e38d719892ad9fc87e409632bc7 |
| C++ | a1ceaceee3c0cdfc1adb8b310e96784747e639c618201a60800253a6081fbee7 |
| Nix scanner | 44bbb370bd5519145e3638315bd81335eecc2458f4efbf706402fa0eb7ffa6d8 |

The fixed official output hashes are from the independent Python construction. The corresponding script PASS and all address, flag and Nix experiments refer to the native tools. [Independent layout](neighbor.py) · [Native outcomes](observed.txt)
