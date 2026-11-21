# Which dependency and path observations commute?

An ordinary package query can distinguish four things here: ordered NEEDED names, the selected search path, interleaving of tagged rows, and obsolete bytes in the linked string pool. The first two can agree when the latter two differ.

## Checked laws

[OrderedEdit.lean](OrderedEdit.lean) imports the executable `DependencyEdit.tagged` and `ClassView.setPathRefs` from product `912e9c71f720acba80fd6ded84fa51b76ca7d18b`. The only new executable definition filters decoded occurrences by tag, preserving order and multiplicity.

* `select_edit` proves that for every tag predicate accepting NEEDED, editing then selecting gives exactly the same tagged sequence as selecting then editing. Every tag predicate excluding NEEDED gives exactly the original projected sequence. This covers drops of repeated names, replacement with equal or different bytes, and prepended added names.
* `set_existing` proves that a pointwise path action changing the tag to any value other than NEEDED commutes with the dependency edit on the **full ordered decoded sequence**. It may keep each occurrence’s own bytes or supply common replacement bytes. Its applicability to ordinary upstream SET requires that the elected occurrences actually undergo that action. A singleton existing path is the simple case. A successful ELF writer must separately realize the decoded bytes in every elected reader.

The first theorem applies directly to the shipping request interpretation. It removes requested original names before applying replacements, retains all surviving occurrences, then prefixes normalized additions. The abstraction permits arbitrary byte arrays and replacement functions. A decoded byte string carries neither its section offset nor its terminating-byte aliases.

## Pinned upstream controls

The C++ in `2b4b49d36b62690860414dd127f567be4f1f3208:src/patchelf.cc` processes path operations before REMOVE, REPLACE and ADD (3012–3025). The relevant consumers are `shrinkRPath` (1725), `modifyRPath` (1809), the three dependency writers (1974, 2000, 2144), and the string-reference traversal (2917). [The runner](replay.py) starts with that revision’s no-RPATH amd64 fixture, runs the actual reference binary, compares its print queries and independently decodes the output’s active SHT_DYNAMIC and numerically linked string pool. [Recorded results](results.json) pin both executable and fixture.

| Control | Ordinary upstream result |
|---|---|
| Create absent RUNPATH and ADD libfoo in opposite command orders | Both print libfoo then libc and the same RUNPATH. Creating the path first puts the added NEEDED before the new RUNPATH. Reversing them puts RUNPATH first. The combined invocation follows the first order even with ADD first in argv. |
| Two RUNPATH rows, force the last row’s existing text | Only the last RUNPATH becomes RPATH. The earlier RUNPATH then wins the ordinary print query with a different spelling. |
| SHRINK with a directory containing old libc, then rename libc | The combined command retains the directory. Renaming first and running SHRINK separately drops it, with identical final NEEDED. The file in the directory supplies an accepted same-machine ELF header to the shrink predicate. |
| NEEDED points eight bytes into RUNPATH, sharing its first NUL | Both orders print the requested new names. SET before REPLACE retains the complete old path in the active linked pool. REPLACE before SET removes it. Equal new path length isolates the shared-string decision at 1913–1935. |

These controls exercise emitted rows, bytes and ordinary print behavior. They do not measure Nix reference scanning or guest execution. The theorems assume successfully decoded occurrences and make no ELF construction, cache, alternate-reader, malformed-input or public command success claim.

## Replay

Use the installed Lean 4.29.1 SDK and a compiled product prefix for the exact 912 revision (the [normal product evidence](../../production-cli-parity/upstream-skips/selected-ea8d81e4a/elf32-add-needed/ordered-add/registered-batch/on-912e9c71/README.md) identifies the source). Run from this directory. The proof compiles with warnings as errors and passes independent kernel checking.

```sh
out=$(mktemp -d "$PWD/.verify-XXXXXXXX")
trap 'rm -rf "$out"' EXIT
export LEAN_PATH="$out:$PRODUCT_PREFIX"
PATH="$SDK/bin:$PATH" "$SDK/bin/lean" -DwarningAsError=true -o "$out/OrderedEdit.olean" OrderedEdit.lean
(cd "$out" && PATH="$SDK/bin:$PATH" leanchecker OrderedEdit)
python3 replay.py "$REFERENCE_PATCHELF" | diff -u results.json -
```
