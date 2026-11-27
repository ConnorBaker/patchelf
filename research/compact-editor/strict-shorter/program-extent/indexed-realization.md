# When can an ELF symbol keep its name and change its string index?

For each original occurrence `u`, solve `lookup(pool[u], word[u]) = wanted[u]` on the same final bytes. RUNPATH wants B. Each symbol ordinal wants its original name. The guest also requires the original byte at the address of its resolved `witness` symbol. Lean already provides the two bounded-spelling inverses, for a fixed index and for an index read from another field. `NeededPool.Family` combines the indirect demands with independent byte observations. Its `source_iff` characterizes existence at those elected sites and permissions. [Spelling inverses](../../../../theory/ElfTheory/Spelling.lean#L56) · [Resource law](../../../../theory/ElfTheory/NeededPool.lean#L223)

In the linked AArch64 DSO the guest reads 9 at the original RUNPATH operand. The solver changed four bytes. File offsets 681 and 683 exchanged A and B. Offsets 552 and 624 changed the two dynamic-symbol name indices from 11 to 9 and from 9 to 11. The output preserved each ordinal, GNU lookup, calls to A and B, and the guest's 9. The private provider changed from 31 to 79. Removing each provider independently distinguished the files. Enrolling an ELF object at the low byte of A's `st_name` excluded that assignment and the research command refused. Enrolling the next byte admitted it. In a table shorter than 256 bytes, fixing both low bytes to 9 forces both indices to 9. At that index the same bounded reader cannot return both A and B. [Source, live lookups and field reads](path-operand.py)

The [research patch](indexed-realization.patch) collects the selector address and linked string bound when the existing symbol traversal reads a row. Its existing callers still project the name/object observation. One caller supplies a new path and another supplies dependency substitution; both use `Family.realize?`. On the same package, a dependency operand can stay at 33 while its spelling changes from libchoice.so to B. The selected executable at `94e13179a` already computes a successful replacement with the retained byte; the added admission here is SET. Earlier fixed-size SET either paid to overwrite the source spelling while holding every observed symbol index and spelling fixed, or kept symbol names in place and tried to change the path index. The solution requires changing both sides of the symbol lookup together. [Selected fitting policy](../../../../theory/ElfTheory/PathFitting.lean#L71) · [Unmarked replacement](../../../../theory/ElfTheory/CachedReplacement.lean#L57)

The research fallback tries the existing command first. Its own source has one changed elected occurrence, an already-resident requested name, coincident named/linked/runtime pool regions, disjoint declared symbol tables, supported relocations and absent resolution cache. It offers the interval spanning the two terminated names and retains the actual enrolled objects and relocation bytes. The first candidate preserved the old cache descriptor `libchoice.so\0?A\0\0` while selecting B; the guest still returned 79. The corrected fallback and the selected release both refused these two marked SETs and preserved the pre-existing destination. Pinned upstream erased the named and process-mapped descriptors and returned (79,46) or (79,0). The process probe reads PT_NOTE directly. [Marked package replay](path-operand.py) · [Negative policy patch](indexed-marked-counterexample.patch)

### What the proof covers

At fixed original selectors and bounds, `Family.from_layout` already proves each role's new name and every retained ordinal's original name. `mappedNames` lifts those equations to the ordered name array. Given the same format, flavor and raw hash bytes, symbol hash interpretation then follows by function congruence. The broader symbol reader independently checked names, descriptors, version bytes, hash indices and other dynamic roles on the four-byte result. Importing its complete reader cost 1,874 extra existing lines. [Pointwise and ordered name laws](../../../../theory/ElfTheory/NeededPool.lean#L116) · [Hash interpretation](../../../../editor/Editor/SymbolHash.lean#L110) · [Broader reader](../../../../editor/Editor/SymbolRename.lean#L23)

The general public source implication is open. The pool traversal also reads fixed-address strings reached through symbol values, section labels, additional dynamic tags, version names and object bytes. A real zero-sized NOTYPE export reads a full C string at its original address even when its `st_name` still spells the same name. Equality of names from the added role/symbol demands alone does not transport these observations. Holding every query span would exclude the four-byte solution. The missing decomposition must express those anchored reads, including shared bytes, and preserve the structural fields that elect each reader on the result. The patch re-runs the pool traversal on the output and compares its answer and sites. A different compatible assignment can remain after that first answer fails validation. [Actual pool acquisition](../../../../theory/ElfTheory/PoolUses.lean#L140) · [Existing exported-string counterexample](../../../../theory/tests/replacement_command.py#L65)

The original 26-line checker constructed a proof of `Addition.PathReads` on each successful SET fixture. Its witnesses include original and fresh directory reads, three selected path readings, original subscriptions, note checks, LOAD mapping and the sparse edits that give the exact published file. The unchanged file fails for desired path B. At `e7b9dc4ec`, path-row enrollment started retaining the original note state on both marked and unmarked sources. The current checker supplies the original cache-absence premise explicitly. It certified a real path change from A to B against the proof libraries at `48dccbc7a`, `248092be5` and `e7b9dc4ec`. It checks supplied files. Deriving the output from resources in the original ELF is a separate obligation. [Result checker](IndexedEffect.lean) · [File relation](../../../../theory/ElfTheory/Addition.lean)

| Local source footprint in physical lines | Selected | With the research realization | Also checking these emitted SET files |
|---|---:|---:|---:|
| Native argv import closure and 120-line C++ adapter | 6,499 | 6,535 | 6,561 |
| With the theory umbrella and its existing proofs at `94e13179a` | 7,127 | 7,163 | 7,189 |
| With the additional original-source law at `48dccbc7a` | 7,144 | 7,180 | 7,206 |

The change adds 4 lines/257 bytes to the shared acquisition and 32 lines/1,862 bytes to the two command sites and joint function. The argv closure grows from 341,576 to 343,695 bytes, with the same 47 local Lean modules. The optional checker adds 1,567 bytes. No existing writer or source proof was retired. On this comparison the result buys one new public package admission. [Selected source contracts](../../../production-cli-parity/option-reachability-67896975/selected-source-contracts.md)

The frozen patch digest is `2bf559234d4921b53940e2bc0dbb56630eab509640bd087e75d8ee0ac07a0b76`. Compiling the 13 affected modules and linking the direct experiment produced `c109b00d6428645bdba06737bd036510362d947e60badc6ba594870774561e80` (8,860,368 bytes), which passed both public publication tests and both independent-byte and cache controls. A cold Lake build over the proof-bearing `48dccbc7a` archive with that exact patch produced `054478f61c6afe026df14aeac8ec1c1144c4a6ac56c7aab2313f9d6537ac9174` (8,499,008 bytes). It passed both public publication probes, the concrete SET file certificate, and both subscriber and cache controls. It scored 21 passes, 45 failures and 9 skips on pinned upstream, with all 74 distinct results unchanged across the 75 entries. An earlier source spelling produced `ba95dcf26acff273e6cebe2316a8348cc2877faa393a656854a99d1b213ed630` on a separate cold Lake build. The selected release executable at both baseline revisions has digest `5d514c3b4dcaf319033e20515289324a35f7d45cac04476261f6937ddde48a0b`.

### Replay

From the repository root, with the pinned Lean 4.36.0-rc2 toolchain on PATH, the commands below use a disposable checkout of just the two Lake packages. The public replays use GNU ld, glibc and an AArch64 or AMD64 host; the measurements above used AArch64.

```sh
here="$PWD/research/compact-editor/strict-shorter/program-extent"
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
git archive 48dccbc7a theory editor | tar -x -C "$work"
git -C "$work" apply "$here/indexed-realization.patch"
(cd "$work/theory" && lake build patchelf-theory)
candidate="$work/theory/.lake/build/bin/patchelf-theory"
python3 -B "$here/path-operand.py" --tool "$candidate" --policy realizes --path-proof "$work/theory"
python3 -B "$here/path-operand.py" --tool "$candidate" --needed --policy realizes
python3 -B "$here/path-operand.py" --tool "$candidate" --enrolled-index
python3 -B "$here/path-operand.py" --tool "$candidate" --marked
python3 -B "$here/path-operand.py" --upstream --policy observe --marked
git -C "$work" apply "$here/indexed-marked-counterexample.patch"
(cd "$work/theory" && lake build patchelf-theory)
python3 -B "$here/path-operand.py" --tool "$candidate" --marked --policy reproduce
```

The [source-only comparison](indexed-source.md) derives the specialized pool observation and original enrollment from a typed acquisition and the existing inverse. It measures both separate and shared acquisition trees, and gives the remaining public correspondence obligations.
