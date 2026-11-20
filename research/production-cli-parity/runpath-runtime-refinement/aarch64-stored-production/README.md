# Stored AArch64 RUNPATH on the production setter

Compare the ordinary four-argument research command at `c34688d3` (independent source rebind `592a9e5d`) with production `eed16cfa`, the bounded production successor `be22952e`, and reference C++ `2b4b49d3`. The seven original sources already succeed under both production executables, for set and separately reopened removal. Three additional stored requests succeed in the successor after changing the section-name spelling. Production `eed16cfa` and the reference C++ command refuse those requests.

## The consumer and the placement

The request asks for exactly one RUNPATH referring to precisely the requested bytes. Ordered nonpath dynamic references and ordered runtime symbol names are retained observations. A zero symbol-name index denotes no name. A nonzero index resolving to empty text denotes a present empty name. On the research side the complete bounded contract includes additional relocation, eager symbol-version and package-version observations, plus separately reopened removal. See the [research contract and independent controls](../packaging-default-role/README.md).

The stored production alternative elects the single PT_DYNAMIC, its numeric SHT_DYNAMIC/STRtab link, DT_STRTAB and DT_STRSZ, and DT_SYMTAB/DT_SYMENT corroborated by one matching SHT_DYNSYM and its numeric pool link. The nominal mapping has to cover the entire selected table and pool. The AArch64 ET_DYN, class, endianness, coincident DYNAMIC extents and matched section-derived symbol count describe this supported source profile. The section labels play no role in these elections.

The allocator runs on pathless input with nonempty NUL-free requested text, an existing first-NUL spelling (possibly a suffix), and space for two terminal records. The following tag must be zero. Its value is untouched. Original and proposed bytes must agree where a selected section, header, retained record or program payload overlaps a proposed write. Earlier selection and byte equations involve only original bytes and the request. The implementation uses the existing first-common-index chooser, assignment licence and emitter. This alternative precedes the existing placements and has no version or architecture dependency upgrade.

In the shipped `bluetooth-sendto` source, the following DT_NULL has value 2646. The earlier generic spare-row helper checks a zero value there. The research reader stops on its tag. The new realization leaves that value intact and changes three bytes in the preceding record. On the original the middle bytes equal the research writer exactly. Existing six other original candidate set/remove pairs are byte-for-byte equal to the predecessor. Differently sized reference files can resolve all observed paths and names.

## Proof boundary

In production `lean/Patchelf/Elf/ClassPathSlot.lean` at `be22952e`, theorem `setClassPath_stored` uses original view election, original preparation and the existing numeric `PathIndex.Resources`. Its conclusion computes the actual public `setClassPath` result and proves the decoded symbol-name array at the source-elected symbol and string ranges equals the source interpretation. `assignPathIndices_useful` supplies computed success. `assignPathIndices_frame` supplies the two raw extent equalities consumed by the same name decoder. Kernel axiom audit reports `propext`, `Classical.choice`, and `Quot.sound`. The independent tests rerun the complete research selector separately from both byte arrays. Universal fresh selector preservation and the complete CLI publication contract remain open for this production alternative. ELF/loader equivalence outside the stated observers is open.

## Attempted refutations

Each of the seven original upstream/production sets was followed by a new removal invocation. The 42 ordinary production/research observations include literal RUNPATH on every middle, empty path lists after removal, unchanged other entries, runtime symbol names, relocation names, selected role bytes, eager version indices and decoded package versions. C++ verdicts and physical hashes are recorded separately. [Complete observations](observations.txt) · [Command outcomes](results.json)

Changing only the seven-byte `.dynstr` spelling in the section-name table to `.DYNSTR` preserves the research source witnesses. The stored successes on the renamed inputs are bluetooth-sendto with `libc.so.6`, the genuine interior suffix `bc.so.6`, and apt with `libc.so.6`. The resulting apt executable runs natively and reports `apt 2.8.4 (arm64)`. All three new files change just three bytes and retain their size. The other two renamed requests still fail in production although research produced original-source witnesses for the vacant and rehome branches. Production standalone removal still rejects the three new stored outputs. These are concrete domain gaps at the next caller. [Qualification, publications and subsequent removal statuses](results.json)

On a separate source, re-elect one singleton runtime DYNSYM over the would-be RUNPATH record. With the original tag zero its symbol has no name. A blind copy of the ordinary three changes leaves the requested path present and changes this actual symbol name. Production refuses, and the preexisting destination remains byte-identical. A stale numeric link also refuses. Mutating one actual symbol-name index in an otherwise good output independently separates the path observation from ordered symbol names. The singleton-overlap source is a synthetic reader discriminator with no native execution claim. [Aliased source computation](alias.py) · [Fresh production reader and axioms](Names.lean) · [Recorded result](alias.json)

## Cost and reproduction

Production Main’s complete project Lean source cone stays at 84 files and grows from 25,044 to 25,134 physical lines (22,433 to 22,514 nonblank). Only ClassPathSlot changes. The 97 compiled setups used 11 rebuilt and 86 inherited artifacts. All 5,139 recorded module bindings rehashed consistently. The native hash is `2ce746c888eff05e926778adbfa983822f697eb1e1e70c37b3e31274431980f9`. This is a coverage increase of 90 physical lines. No complete suite or full architecture simplification is claimed. [Bindings](bindings.json)

Compile each production executable on its indicated commit under the production toolchain. Use the independent research source, imports and seven binary triples from the [source-election replay](../packaging-source-election/independent/README.md) at `592a9e5d`. The authority argument is the independent work directory containing `literal-source.json`, `ordinary.json`, `ordinary controls/`, `imports/` and `repo/`. Separate public invocations are made for set and remove. Case names, exact text and source digests are checked from that authority.

```sh
python3 replay.py --authority "$research_replay" --baseline "$eed_binary" \
  --candidate "$stored_binary" --cpp "$reference_binary" --lake "$rc2_lake" \
  --mathlib "$mathlib" --out "$new_output"
python3 alias.py --original "$new_output/bluetooth-stored-libc.so.6/source" \
  --candidate "$stored_binary" --lean-project "$stored_tree/lean" \
  --lake "$production_lake" --out "$new_alias_output"
```
