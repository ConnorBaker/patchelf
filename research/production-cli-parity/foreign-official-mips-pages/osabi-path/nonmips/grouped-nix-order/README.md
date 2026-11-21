# Grouped OS ABI + Nix path: ordered meaning and loader evidence

This is finite input-bound native evidence for joint product `d9e9a3d88`, native SHA `df2b697a96cc45859839ac0a356faf074debc77cfa5bce5f9c7170f3b544892e`. It is neither a source-usefulness theorem nor complete loader equivalence. No production change or compiler build is included.

The exact installed AArch64 Nix source has SHA `099b6b11e5063e0dedf60106a73ce6267634182cbf6b41d888d660c07f4adb1d` and size 8,288,104. `inputs.json` binds the original interpreter and comparison native. `results.json.gz` retains the complete request, arguments, original/output digests, direct independently selected linked and PT_DYNAMIC/DT_STRTAB observations, and raw loader listings.

Each command supplies `--set-os-abi @ff` (one byte FF), then `--set-os-abi gnu`, then `--allowed-rpath-prefixes @missing`, optional `--force-rpath`, and `--set-rpath ('$ORIGIN/libs:' ++ original path)`. Each output is a fresh directory's `nix`. Neither input nor output is overwritten while executing. The nonexistent prefix file stays nonexistent. The input digest is unchanged after execution.

| Result | Ordinary joint | Forced joint | Forced C++ |
| --- | --- | --- | --- |
| Public command / `nix --version` | 0 / original text | 0 / original text | 0 / original text |
| Path string-ref slot | 0 RUNPATH | 13 RPATH | 0 RPATH |
| Correct 770-byte requested text | yes | yes | yes |
| Ordered 13 nonpath NEEDED names | unchanged | unchanged | unchanged |
| Exact pointwise path substitution in all string refs | yes | no | yes |
| Ordered normalized nonempty loader name/file pairs | original 75 | original 75 | original 75 |
| Raw listing lines, first run | 75 | 76 | 76 |

The original first run printed 76 lines. Forced joint changes interleaving of the single path row with NEEDED rows; it does not change the selected path text/tag or NEEDED relative order in either direct reader. DYNAMIC remains at physical 4,047,296; joint pool moves from 83,692 to 8,323,804 and C++ pool to 8,325,880. This records actual direct nominal-backed selection, not all page-world reader equivalence.

The 75 named loader pairs agree **in order**, including paths, not merely as sets. ASLR addresses are excluded from that comparison. The blank address line is kept separately. In an additional original-only `LD_DEBUG=files` probe, its address exactly matches the loader's explicitly named original Nix main-map base; `linux-vdso.so.1` is separately printed. `anonymous.json` preserves the compact discriminant. We do not identify arbitrary bare addresses by their text alone. Root's independent run had different blank-line counts across these same commands; our fresh replay also permits count variation. No unnamed-line count or raw address equality is asserted as retained semantics.

For explanatory primary-source context, [glibc rtld.c](https://github.com/bminor/glibc/blob/7b543dcdf97d07fd4346feb17916e08fe83ad0ae/elf/rtld.c#L1925) formats link-map names and map-start addresses, while [get-dynamic-info.h](https://github.com/bminor/glibc/blob/7b543dcdf97d07fd4346feb17916e08fe83ad0ae/elf/get-dynamic-info.h#L41) indexes ordinary singleton tags by tag value. Those upstream sources illustrate why this interleaving alone is not a changed singleton path selection. They are **not** a source-build binding for the installed loader, which reports glibc 2.44 and is separately hashed.

Replay on the recorded installed Nix/cache host:

```
python3 replay.py --output /absolute/fresh/results.json.gz
```

Requires Python 3, zstd, the source/interpreter and the two recorded permanent native cache files. It creates one auto-cleaned temporary directory, checks native/source hashes, executes three commands, checks requested path/nonpath meanings and ordered named loader pairs, and records each independent listing. It builds nothing. Anonymous display lines and raw addresses are intentionally not fixed. The additional debug probe is preserved separately rather than required to reproduce an ASLR-dependent display. `portable.json` records a clean fresh-directory replay with identical emitted hashes.
