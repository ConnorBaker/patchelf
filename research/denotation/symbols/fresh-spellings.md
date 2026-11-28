# What can the original GNU library's LOAD gap hold?

The original library has 49,580 file bytes between its two LOADs. Its full requested symbol rename fits there even if every nonempty original name occurrence receives a separate terminated spelling. Keeping its complete old string pool as a prefix rules out this placement. The deciding grant is permission to change the original string indices held in the elected fields. A package can grant the new names and still require particular old index bytes. [Original and emitted ELF, loading conditions and competing layouts](official-many.md)

For each original field, read its bounded spelling, substitute the requested name for a dynamic symbol and retain the spelling for the other roles. A zero `st_name` denotes an unnamed symbol. Represent it with index zero. Give a present empty string a distinct nonzero index. Start with a single NUL and append the present, NUL-free spellings in reverse field order. The index for each newly appended name is the previous table size. Lean's existing `StringPool.allocated` proves the new bounded lookup; `Indirect.spelling_retained` and the existing `Removal.mapM_image` transport the earlier lookups through the append. The structure returned by this total function carries the complete list of answers, an upper bound for each index, and the exact size, one plus the sum of the present spellings' lengths including their terminators. [Certified packer](tests/FreshSpellings.lean) · [Single-name allocation and retention](../../../editor/Editor/StringPool.lean) · [Zero and bounded symbol names](../../../theory/ElfTheory/Indirect.lean)

`FreshSpellings.from_source` takes a successfully read original roster and its requested names. If the computed width fits the supplied capacity and the index fields can encode that width, the existing `supply?` returns the stated fresh bytes and field assignments. The shape of the returned name vector and the bound on every emitted index are kernel checked. The test separately decodes the serialized bytes at **each field's own width** and reads the target name. The source reader reuses the selected ELF64 little-endian `Removal`, `VersionOwners`, `PoolUses` and `Versions` acquisitions. It requires one bounded string pool and excludes a co-owning static symbol table and section-name table. On the requester, it acquires two 8-byte NEEDED words, the 4-byte version-provider word and two 4-byte required-version-name words. [Original reader and source law](tests/OriginalNames.lean) · [Field and independent byte checks](tests/FreshSpellingCheck.lean)

| Actual map | Forward provider, 2,007 words | Forward requester, 2,014 words | Reverse provider | Reverse requester |
|---|---:|---:|---:|---:|
| 2,000 definitions | 40,978 B | 41,060 B | 10,978 B | 11,060 B |
| All 2,004 names | 41,038 B | 41,120 B | 10,978 B | 11,060 B |

Three original field values survive in each forward assignment. On the full provider map, `__cxa_finalize` has an original `st_name` of 70 at file offset 14,760 and receives 41,008. Holding the low byte rejects these word assignments; holding the fourth byte permits them. Removing one byte from the 41,038-byte grant rejects this particular table. Different ordering or suffix sharing can change those boundaries. In the reverse column the input is the file already emitted by the separately checked compact placement. The source verification retains `libmany-syms.so`, `libc.so.6` in both the dependency and version-owner roles, `GLIBC_2.17` and `GLIBC_2.34`. The requester capacities in this table count names; placement and its page permissions have separate conditions. [Independent compact placement and reverse reader](official-many.md)

On the actual GNU source, the other reviewer substituted these exact packets and **all** assigned indices into the existing placement and hash serializer. The full and definitions-only DSOs passed the broader fresh symbol/version/hash reader; their SHA-256 digests start with `a3212b10` and `a1fe99c9`. The definitions-only requester (`f95c41bd`) ran against both providers with `LD_BIND_NOW=1`. The broader requester reader still rejects its ambiguous nominal LOAD. These successes concern the constructed package representations. The ordinary command still needs a supported relocation of the pool, hash tables and their owners for this source, including the public reverse command. [Executable placement and guest receipt](official-many.md)

The packer and its proofs occupy 53 lines / 2,404 bytes. Original acquisition, serialization and the source theorem bring this to 123 lines / 6,012 bytes. The research driver adds 41 lines / 2,556 bytes. All project imports are already reachable from the selected editor. This experiment supplies a fresh-table assignment to a separate placement constructor. It retires no existing public branch and establishes no reduction in the complete editor or new ordinary suite pass. [Packer](tests/FreshSpellings.lean) · [Source and caller](tests/OriginalNames.lean) · [Selected whole-product baseline](../../current-plan.json)

## Replay

Use the original two files and `all`/`live` maps from the [official reproduction](official-many.md#replay). Each map line contains the old and new name separated by one space. From the repository root, with the pinned Lean 4.36.0-rc2 SDK on PATH and the existing selected build available, set `fixtures` to the directory containing the two ELF files and `maps` to the directory containing the two maps. This checks the definitions-only requester and full provider in isolated storage.

```sh
repo=$PWD
d=$(mktemp -d)
trap 'rm -rf -- "$d"' EXIT
cp "$repo"/research/denotation/symbols/tests/{FreshSpellings,OriginalNames,FreshSpellingCheck}.lean "$d/"
cd "$d"
export LEAN_PATH="$d:$repo/theory/.lake/build/lib/lean:$repo/editor/.lake/build/lib/lean"
lean -DwarningAsError=true -o FreshSpellings.olean FreshSpellings.lean
lean -DwarningAsError=true -o OriginalNames.olean OriginalNames.lean
lean -DwarningAsError=true --run FreshSpellingCheck.lean "$fixtures/libmany-syms.so" "$maps/all" forward 41038 provider.pool
lean -DwarningAsError=true --run FreshSpellingCheck.lean "$fixtures/many-syms-main" "$maps/live" forward 41060 requester.pool
```

The adjacent `.words` files list the original field offset, width and new index in decimal. With an already emitted ELF as input, the same checker accepts `reverse` and the original map. The two-column map parser in this driver is scoped to the official reproduction.
