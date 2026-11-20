# Ordinary projected RUNPATH print

The 3deda9ab executable prints the path that controls native library selection in all 44 matrix entries where both the read and the program succeed. The two remaining entries exercise an out-of-bounds selected index and a file without PT_DYNAMIC that faults on execution. The measurement covers 46 rows and 41 distinct input SHA-256 values. It includes both prior and current setter publications even where their bytes coincide. [Paired counts](comparison.json) · [Final commands and native observations](final-46.json.gz)

| Result on the paired AArch64 files | 744d274a | C++ 2b4b49d3 | 3deda9ab |
|---|---:|---:|---:|
| Printed spelling selects the observed provider | 17 | 29 | 44 |
| Printed spelling selects a different provider | 5 | 10 | 0 |
| Print or execution failed | 24 | 7 | 2 |

The comparison checks both APT's version and glibc’s initialized library pathname. Changing only DT_STRTAB from a pool spelling A to a second pool spelling B gives B under the new printer and glibc. The prior Lean printer and upstream still report A. Holding the pool fixed and moving only the section DYNAMIC row origin also lets the two older printers report A while the runtime chooses B. Historical 1,541-byte outputs give the corresponding package case. The new printer reports the requested spelling on the first and `LIBCXX_3.4.32` on the second. GNU readelf and the upstream printer report empty and requested text respectively.

The new printer also returns the selected last RUNPATH when an unused SONAME, NEEDED or shadowed path index is invalid. It refuses when the selected index is out of bounds. Invalid raw UTF-8 remains observable as bytes. The raw FF and genuine UTF-8 replacement character directories produce stdout FF 0A and EF BF BD 0A and initialize different providers.

## Section-only and debug files

An independent ELF64 AArch64 ET_DYN has no program headers or symbols. It contains one SHT_DYNAMIC and two physically separate string sections. Its file header retains the 56-byte program entry size with a zero count. One pool is named `.dynstr` and spells A. The DYNAMIC section links numerically to the other pool.

| Linked value or condition | 744d274a | C++ | 3deda9ab |
|---|---|---|---|
| A, with section linking to the named pool | A + LF | A + LF | A + LF |
| B at index 1 of the second pool | error | A + LF | B + LF |
| FF at index 1 of the second pool | error | A + LF | FF 0A |
| Empty string at index 1 of the second pool | error | A + LF | LF |
| Missing linked section or duplicate SHT_DYNAMIC | error | A + LF | error |
| ET_REL or ET_DYN with zero program entry size | error | error | error |

Running GNU objcopy `--only-keep-debug` on the pristine package APT yields SHT_NOBITS `.dynamic`, SHT_NOBITS `.dynstr`, and a PT_DYNAMIC with zero file size and 592-byte memory size. All three printers succeed with zero stdout bytes. On the earlier synthetic control only the section type changes, while PT_DYNAMIC still contains a RUNPATH. The new printer returns that runtime value and glibc executes it. [All 225 invocations, source hashes and readelf geometry](forms.json.gz)

The command forms cover plain print, repetition of the flag, debug, explicit output, and debug with explicit output. Across 15 inputs and all three executables the five forms retained the same status and stdout for each tool and file. On every successful explicit-output call the destination equals the input byte for byte. On every refusal the preexisting destination sentinel survives. The receipt records debug diagnostics separately and normalizes the two measured pathnames.

The final executable has SHA-256 `744f7960c979e1adfe4dda23960f59c01579e20927d82caae46c6aceb5b317c6`. The earlier candidate had SHA-256 `c1306026a1f3a241295f77cbc0d8425d0fa403daa81ea09c194e4678411e3ff3`. The paired plain-print outcomes agree exactly on all 46 entries. [Earlier candidate receipt](draft-46.json.gz)

## Replay

Use the parent packet's fixture, APT-provider and C++ inputs. Run from this directory with a fresh output directory, the two pinned production executables and GNU binutils. The 15 additional cases include standalone test files and the genuine objcopy product. Supply absolute paths.

```sh
mkdir "$OUT"
python3 ../print.py --out "$OUT/final" --apt /usr/bin/apt --provider "$PROVIDER" --cli "$FINAL" --cpp "$UPSTREAM" --readelf "$READELF" --repeats "$OLD_REPEATS" --current_repeats "$REPEATS744"
gzip -dc final-46.json.gz | cmp - "$OUT/final/results.json"
python3 sections.py --apt /usr/bin/apt --objcopy "$OBJCOPY" --old "$CLI744" --cpp "$UPSTREAM" --candidate "$FINAL" --readelf "$READELF" --matrix "$OUT/final" --out "$OUT/special"
gzip -dc forms.json.gz | cmp - "$OUT/special/results.json"
python3 compare.py --baseline ../printers.json.gz --draft draft-46.json.gz --final "$OUT/final/results.json" --special "$OUT/special/results.json" --out "$OUT/comparison.json"
cmp comparison.json "$OUT/comparison.json"
```
