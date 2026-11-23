# Small executable ELF editor

This Lean 4.29.1 comparison implements an OS ABI field update, ordered dependency substitution and provider-sensitive RUNPATH shrinking. It reads and writes real files. The CLI also prints the OS ABI, needed names and search path. It uses the Lean standard library and a POSIX output primitive. The broader existing Lean editor is a comparison point. [Full upstream operation inventory](../research/production-cli-parity/option-reachability-67896975/selected-source-contracts.md)

From this directory on Linux with a C compiler and the pinned toolchain:

```sh
lake build patchelf
.lake/build/bin/patchelf --print-needed ./libexample.so
.lake/build/bin/patchelf --replace-needed libold.so libnew-longer.so --output ./updated.so ./libexample.so
python3 -B tests/comparison.py .lake/build/bin/patchelf
```

## Interpretation and construction

| Meaning | Implementation and proof |
| --- | --- |
| Read or replace the OS ABI byte of an admitted ELF header | Lean’s array update laws prove that the header still qualifies, its ABI reader returns the requested value, and every other byte lookup agrees. [Header](Editor/Header.lean) |
| Substitute NEEDED names in occurrence order and retain the other observed names | Section and runtime table declarations elect a string pool. The request maps the ordered readings. A finite search reuses an existing spelling, including a suffix. A missing NUL-free name can be appended at the old pool length. Its index and lookup proof are computed together. [Pool](Editor/StringPool.lean) · [ELF interpretation](Editor/Dynamic.lean) |
| Shrink the search path against its original dependencies | Ordered monadic filtering asks the environment about each still-unresolved dependency. Relative components survive literally. The file entry supplies a provider lookup and applies the shrink before dependency substitution. [Search](Editor/SearchPath.lean) · [File entry](Main.lean) |

For dynamic edits the same reader interprets the original and emitted ELF. For every successful edit, Lean proves the emitted name sequence equals the requested transformation of the original sequence. It also proves retention of all successful old pool indices under the append policy. The allocator's existence proof holds for every NUL-free name. Whole-file success from original layout resources still needs a proof. The header check and finite name observations have narrower scope than complete ELF validity and loader behavior.

## Comparison and remaining gaps

Tested on AArch64 Linux. Dynamic editing currently requires little-endian ELF64 with agreeing section and mapped tables. Growth can copy a pool into disjoint zero padding by extending its file-backed LOAD within the implementation's 4 KiB placement rule. The current code handles a single RUNPATH for shrinking. Split tables, dependency replacement on versioned files, and cache-marked edits have explicit limitations. Filesystem probes of provider names require UTF-8. The table checks cover declared extents. General page-rounded mappings remain open.

The test builds upstream commit `2b4b49d36` and GNU fixtures, checks independent `readelf` observations, loads providers, and executes a newly published file. A combined shrink and rename keeps the old directory. Two separate calls in reverse operation order keep the new directory. Both produce the new dependency name. An old provider name in a version requirement explains why renaming just the NEEDED field can make a library unloadable. [Comparisons](tests/comparison.py)

The original full search-path string occurs once in the unshared shrink fixture. Upstream removes it, while this allocation policy leaves two copies even though the loader reads the requested shorter path. That matters for detecting package references in Nix. A retained SONAME can also name a suffix of the old path. A realization that scrubs bytes must account for both consumers. [Upstream removal of obsolete search text](https://github.com/NixOS/patchelf/blob/2b4b49d36b62690860414dd127f567be4f1f3208/src/patchelf.cc#L1901-L1934)

This comparison has 505 physical Lean lines across the command, interpretation and proofs, 33 C lines for POSIX publication, 16 lines of Lake configuration, and 315 Python test lines. It imports no project code from the earlier editor. Whole-command coverage and a matched-coverage size comparison for the complete editor remain open.
