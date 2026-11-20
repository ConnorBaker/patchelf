# Exported objects and functions without runtime version indices

An unversioned shared library can export the first of two real functions named `answer`. On a dependency rename, an edit of the SysV chain can change that function's result from 35 to 88. Production `72a39286` detected this change and declined. Production `05c858ff` successfully renames the dependency while keeping the function returning 35. We verified both a fresh link with no version script, no version sections and no runtime version tags, and an independently generated file with stale section-only version declarations. [Assembler source](plain.s) · [Creation of the lookup overlap](plain.py) · [21 actual public commands](results.json)

The program reads the ordered hash paths, the selected symbol records, and their referenced names in either case. A runtime VERSYM pointer and its halfword array are optional. The recorded sources elect 41 symbol records in each program-header role and elect no version array. For the fresh link, the shared word is both `DT_NEEDED`'s index and the successor of symbol 40 in the SysV hash table. Writing index 14 in place of 17 selected the other function. Overwriting the old dependency spelling at index 17 kept the original order. Both edits printed the requested dependency name. [Source-only qualification](source-qualification.txt) · [glibc's actual SysV lookup](https://github.com/bminor/glibc/blob/glibc-2.39/elf/dl-lookup.c#L400-L461)

The source predicate executes `spellingMaterials source old wanted` and then decides `StoredNeeded.Licensed source writes reads`. Its inputs are the original bytes and the request. Besides the other existing source checks, the protected spans include selected symbol records, their names through the terminating NUL, section-declared version definition records and names, and affected file bytes backing mapped objects. The existing `spellBytes_useful` theorem derives emission of the planned writes and retention of the chosen source spans from this licence. The finite results below independently execute the public CLI including its reopened checks. A general theorem deriving success of every subsequent public check from this licence alone remains open. [Executable source predicate](SourceQualification.lean) · [Actual diagnostic](source-qualification.txt)

| Original source and replacement | Spelling licence | Actual public operation and fresh guest |
| --- | --- | --- |
| Linked without versions, replace with `V2` | yes | Succeeds, `answer()` returns 35 |
| Section-only version metadata, replace with `V2` | yes | Succeeds, `answer()` returns 35 |
| A mapped symbol is named `old.so`, conflicting index | no | Refuses and retains the destination |
| Same mapped symbol name, independent index | no | Stored replacement succeeds and both named functions remain callable |
| A three-byte exported object contains `old`, replace with `V2` | no | Refuses and retains the destination |
| Same object, replace with `old` | yes | Succeeds and the object still contains `old` |
| Exported object points to the dependency index, replace with `V2` | yes | Spelling succeeds, underlying object still starts with `11 00 00` |

The two object cases distinguish object identity from its contents. An intermediate names-and-records reader allowed the guest's three-byte object to change from `6f 6c 64` to `56 32 00`. Protecting only the spelling writer still allowed an indexed edit to change a different exported object from `11 00 00` to `0e 00 00`. The final public comparison reads the actual sized, ordinary, defined STT_OBJECT contents using the same ordered page interpreter. The spelling licence computes which proposed file bytes actually back those objects. Equal overlapping bytes satisfy it. The regular public command also protects objects when it chooses an indexed edit. [Independent guest pointer dereference](data.c) · [Controls with both placements](results.json)

The object reader deduplicates identical address/length pairs and budgets the sum of admitted sizes by the physical file size. Distinct overlapping extents may consume the budget more than once. This is a supported resource bound. It can exclude an otherwise usable library with large zero-initialized objects. The observation describes initial mapped bytes for the modeled ELF32 i386 roles; function-body effects, arbitrary runtime writes, TLS objects, resolver execution, symbol scope and interposition require their own observations.

Production `05c858ff185f55ca449a07e4ac9e77346d356204` adds 89 lines and removes 30 across four files relative to `72a39286`. The verified native product is SHA-256 `84b2f8d8d25878d03a30d14a1a9c6d6c0b9bc6bf7a6e2f146ac80acdcbe63f1d`. Seventeen source-reverse modules were rebuilt on the registered c7e8e234 base, 79 inherited modules matched and all 5,037 original compilation-time bindings were rechecked. The native link was rerun explicitly. [Source and artifact binding receipt](bindings.json) · [Replayed thirteen preceding cases](previous-counts.json) · [Replayed order and causality controls](previous-routes.json)

## Reproduce

Run the [original provider generator](../README.md) followed by the [hash-route replay](../lookup-routes/README.md) to create `OLD_FIXTURES`, `ROUTES_FIXTURES` and the independent `DLSYM` guest program. Give this new harness the c7e8e234, 72a39286, and 05c858ff executables as its three comparators. It links the new library from source and asserts the absence of every GNU version section before constructing the overlap.

```sh
python3 replay.py --prefix "$PREFIX" --qemu "$QEMU_I386" --dlsym "$DLSYM" \
  --parent-files "$OLD_FIXTURES" --stale "$ROUTES_FIXTURES/unversioned-sysv.so" \
  --baseline "$C7E8" --routes "$P72A" --candidate "$P05C" --out "$FRESH"
```

From the built 05c858ff Lean project, the source-only probe takes the request followed by the files to inspect.

```sh
lake env lean --run "$PACKET/SourceQualification.lean" V2 \
  "$FRESH/ordered.so" "$FRESH/stale.so" "$FRESH/live-name.so" \
  "$FRESH/live-name-stored.so" "$FRESH/object.so" "$FRESH/index-object.so"
lake env lean --run "$PACKET/SourceQualification.lean" old "$FRESH/object.so"
```
