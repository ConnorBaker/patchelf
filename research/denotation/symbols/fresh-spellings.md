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

## Can the reverse keep every active string index?

On the full-map provider above (`a3212b104c82`), every requested name is a proper prefix of its spelling at the existing index. The bounded reader needs the prefix followed by NUL. For this input the prefix bytes already agree, so each changed name demands one new NUL. The existing hash serializer takes the requested names in ordinal order. One call to `Dynamic.writeSymbolTables` offers the new pool and hashes against the **original** object's section, memory and metadata readers. The executable checks the existing full symbol reading on the emitted file. This uses the same writer as symbol-version edits. [Executable derivation](tests/ReversePrefixes.lean) · [Original framing](../../../editor/Editor/Dynamic.lean) · [Symbol-version caller](../../../editor/Editor/SymbolVersion.lean)

Of 2,007 symbol rows, 2,004 needed new NULs. The other 7,973 differing bytes were all inside the original GNU hash table. The output (`7266961267b1`) stayed 286,520 bytes, preserved all index words, and ran the original immediate-binding requester through all 2,000 calls. A subsequent ordinary broader SET printed `changed_rpath` and the requester again exited 0. On the same input the ordinary broader reverse (`7144901123af` native) also ran the requester. Its file grew to 380,167 bytes, moved 2,004 indices and kept every original pool byte. The selected product (`5e0f56db314b`) refused the rename option. Both successful reversals changed the weak `__cxa_finalize` GLOB_DAT answer from null to libc in the same environment. A requirement to preserve that original absence conflicts with this newly requested lookup. [Ordinary script and weak lookup control](official-many.md) · [Actual weak slot reader](tests/weak-bindings.py)

The independently elected static ELF OBJECT `completed.0` was given section `.dynstr`, size one, and the VA of the first underscore of `f1_special_suffix` (185458). The original loaded byte was 95. The framed joint write refused. Moving the same object one byte further admitted the write and retained 115 and the terminated suffix `special_suffix`. The ordinary broader reverse preserved the object and admitted both inputs by moving the indices. Thus an eligible fixed-index assignment can avoid placement altogether, while this same pair of original readers rules out retiring the existing choice of indices. [Source-elected controls and exact changed-coordinate check](tests/reverse-prefixes.py)

On fixed geometry, each target at an index has a coordinate request given by `Spelling.at_iff`. Combining those requests with original subscriptions and fixed truthful hash bytes has a solution exactly when coincident requests agree (and constant probes have the requested value). The research command checks publication on a bounded source class. There is no command-level theorem deriving fresh owner election or complete dynamic lookup from those byte equations. This provider has GNU hash only. The existing equal-width ordinal inverse, path-fitting operation with retirement of private bytes, and broader growing rename each cover inputs or readers outside this experiment. The research executable is 31 lines / 1,779 bytes. Its 13 imported project modules including `Editor.SymbolRename` occupy 3,415 lines / 184,986 bytes; the selected command would newly reach 1,873 lines / 109,222 bytes in `Editor.Dynamic` and `Editor.SymbolRename` prior to any new entry or source proof. Whole production retirement remains zero. [Bounded spelling](../../../theory/ElfTheory/Spelling.lean) · [Finite coordinate law](../../../theory/ElfTheory/Coordinates.lean) · [Earlier ordinal inverse](../../compact-editor/rename-lookup/unchanged-index/OccurrenceRename.lean) · [Existing path meaning](../../../theory/ElfTheory/PathFitting.lean)

To reproduce from the `provider.pool` and its `.words` above, use a new private case directory. `OfficialPool` supplies the same in-file geometry and actual forward hash used for the source of the reverse. The Python replay runs Lean, the source-elected controls and the following ordinary command in automatically removed storage. It requires the pinned Lean on PATH and the same LEAN_PATH as above.

```sh
case_dir="$d/reverse-input"
mkdir "$case_dir"
cp "$d/provider.pool" "$case_dir/table"
python3 - "$fixtures/libmany-syms.so" "$d/provider.pool.words" "$case_dir/indices" <<'PY'
from pathlib import Path
import sys
src, words, dst = map(Path, sys.argv[1:])
b = bytearray(src.read_bytes())
for row in words.read_text().splitlines():
    pos, width, i = map(int, row.split())
    b[pos:pos+width] = i.to_bytes(width, 'little')
dst.write_bytes(b)
PY
probe="$repo/research/denotation/symbols/tests"
lean -DwarningAsError=true --run "$probe/OfficialPool.lean" "$fixtures/libmany-syms.so" 41038 "$maps/all" "$case_dir"
python3 -B "$probe/reverse-prefixes.py" "$case_dir/out" "$maps/all" "$fixtures/many-syms-main" "$repo/editor/.lake/build/bin/patchelf"
```
