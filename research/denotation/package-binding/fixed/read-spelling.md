# Reading a compatible fixed-position spelling

`FixedSpelling.derive_reads` connects a source write to the real constructor and string reader. Suppose the original requirements yield a compatible assignment containing the requested bytes of a name and its terminating NUL at offset `i` in a declared pool. If the name has no embedded NUL and the spelling including its terminator fits at that offset, the constructor succeeds and `Editor.StringPool.lookup` on that pool in the emitted file returns the requested name. An unchanged name uses the same proof. Any number of other names can share its bytes, including the terminator. The bounds of the enrolled terminal cell imply that the spelling lies inside the file. [Both checked laws](ReadSpelling.lean) · [Original assignment and byte law](FixedSpelling.lean) · [Project string reader and its append laws](../../../../editor/Editor/StringPool.lean)

The proof reuses Lean's `ByteArray.extract_eq_extract_iff_getElem` and the selected string reader's `allocated` and `retained` theorems. It checks 59 research lines over one direct import, the existing 72-line FixedSpelling. Its full project source import graph has 2,973 lines including the seven previously imported editor modules (2,842 lines). This adds no executable editor lines or libraries. Both public theorems use standard `propext`, `Classical.choice` and `Quot.sound`. [Fixed constructor and its complete existing costs](README.md)

For a concrete overlap, changing `cart` to `dart` preserves a second incumbent demand for the suffix `art`. An empty spelling can start at the same terminator. Excluding the terminal byte from the pool makes the real lookup fail. Requiring `ark` at the suffix makes the original assignment incompatible. The theorem also admits a declared pool extending past EOF when all bytes needed by the enrolled name are present. It uses the supplied original pool and operand coordinates; transporting the ELF readers that elect those coordinates and establishing their original membership for each public operation remain further obligations. [Current complete byte/process comparisons](README.md) · [Independent mapped ELF reader](../ElfInput.lean)

With the selected editor and Batteries proof build available, run the following from the research checkout root.

```bash
set -eu
r=$PWD
w=$(mktemp -d)
trap 'rm -rf -- "$w"' EXIT
export PATH="$HOME/.cache/patchelf-research/sdk-recovery-20261120/lean-4.36.0-rc2-linux_aarch64/bin:$PATH"
export LEAN_PATH="$w:$r/editor/.lake/build/lib/lean:$r/editor/proofs/.lake/packages/batteries/.lake/build/lib/lean"
cd "$r/research/denotation/package-binding/fixed"
lean -DwarningAsError=true -o "$w/FixedSpelling.olean" FixedSpelling.lean
lean -DwarningAsError=true -o "$w/ReadSpelling.olean" ReadSpelling.lean
(cd "$w" && leanchecker --fresh ReadSpelling)
```
