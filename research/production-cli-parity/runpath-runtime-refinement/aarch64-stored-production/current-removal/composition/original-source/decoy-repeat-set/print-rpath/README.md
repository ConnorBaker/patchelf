# Printing search paths from concrete ELF declarations

A single AArch64 APT source provides all the controlled path rows and strings. The 46 inputs were read without modification by the ordinary 744d274a path printer, the pinned upstream 2b4b49d3 C++ command and GNU readelf. Each executable was then invoked using AArch64 glibc with a callable provider under each tested directory spelling. The native result includes the library selected by glibc and APT's printed version. [Exact stdout bytes, statuses, diagnostics, readelf rows, provider and input hashes](printers.json.gz)

| Selected declaration on the changed file | 744d print | C++ print | Actual glibc search |
|---|---|---|---|
| Original APT without path | LF | LF | system |
| RPATH A followed by RUNPATH B, or its reverse | B + LF | B + LF | B |
| Two RUNPATHs A then B, or two RPATHs A then B | B + LF | B + LF | B |
| RPATH A and present-empty RUNPATH, either order | LF | LF | system |
| Raw FF directory | FF 0A | FF 0A | raw FF, APT 7.5.3 |
| UTF-8 replacement character directory | EF BF BD 0A | EF BF BD 0A | UTF-8 directory, APT 6.4.2 |
| Named and linked pool A, runtime pool B | A + LF | A + LF | B |
| Named and runtime pool A, linked pool B | error | A + LF | A |
| Named pool A, linked and runtime pool B | error | A + LF | B |
| Named section declares A, runtime has no path | A + LF | A + LF | system |
| Named section has no path, runtime declares A | LF | LF | A |
| Named section declares A, runtime declares B | A + LF | A + LF | B |
| SHT_NOBITS named DYNAMIC, runtime declares A | zero bytes | zero bytes | A |

An invalid RPATH that follows a valid RUNPATH makes 744 refuse. C++ ignores that RPATH and prints the valid RUNPATH. Putting the invalid RPATH first makes both printers refuse. An invalid SONAME also makes only 744 refuse, while an invalid NEEDED makes both refuse. Rows after the first DT_NULL do not affect either result. Removing PT_DYNAMIC leaves a file whose section-only path both printers still report, although it terminates with SIGSEGV when executed. These distinctions use the actual status and stdout, so a blank line remains distinguishable from a successful zero-byte output.

On the two decoys, 744 refuses on both originals, both first publications and both repeated publications. These measurements include both the earlier 9796 publications and 744's own ordinary setter outcomes. C++ and readelf print empty text for the first 1,541-byte publication and the requested spelling for its repeated publication. The loader finds the requested provider on the first and the system provider on the second. Interpreting the same rows using the numeric section link and the separate DT_STRTAB pool gives the requested spelling on the first and `LIBCXX_3.4.32` on the second. [Direct named, numerically linked and runtime row readings](declarations.tsv)

The file generator derives both pools, their two-sided permutations, the extra section DYNAMIC copy and raw filename controls from the pinned APT bytes. The provider contains a separate version literal for A, B, FF, EF BF BD and GLIBCXX_3.4.32. The native program and loader run without a library-path override.

## Replay

Use the pinned command binaries and the matching AArch64 kernel/package environment. `OLD_REPEATS` and `REPEATS744` are fresh outputs of the parent packet's `Repeat.py` with the 9796 and 744 normal commands respectively. `LEAN744` loads the 744 production modules. Pass absolute paths and run from this directory.

```sh
python3 print.py --out "$OUT" --apt /usr/bin/apt --provider "$PROVIDER" --cli "$CLI744" --cpp "$UPSTREAM" --readelf "$READELF" --repeats "$OLD_REPEATS" --current_repeats "$REPEATS744"
gzip -dc printers.json.gz | cmp - "$OUT/results.json"
LC_ALL=C "$LEAN744" --run "$PWD/Declarations.lean" "$OUT"/*.elf > "$OUT/declarations.tsv"
cmp declarations.tsv "$OUT/declarations.tsv"
```
