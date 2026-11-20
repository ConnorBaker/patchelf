# Versioned exports reached through a DSO handle

A package dependency rename changed which version of an exported function applications could call. A fresh process opened the generated i386 shared library, requested `answer` by name and version with `dlvsym`, and executed the returned address. Before editing, `answer@V1` returned 35 and `answer@V2` was absent. Production `10e41b0d` successfully replaced the dependency and reversed both results. The provider contains no relocation demanding this symbol. The original and replacement dependencies are distinct files with identical code. The driver returns 92 specifically for a failed symbol lookup. [Driver](fixture/driver.c) · [Source variants and outcomes](results.json)

The ELF declares two dynamic symbols in both its section and SysV hash header. The export has ordinal three. Making its mapped VERSYM word overlap the dependency string index exposes the omission. Retargeting the dependency changes index 14 to 31; the image defines V1 and V2 at those version indices. Moving the VERSYM bytes out of the way or declaring four symbols rescues the old editor. Both program-header roles of the old production reader acquired four bytes. The corrected reader acquired ten on the same file. [Fixture construction](mutate.py) · [Both old role readings](old-roles.txt) · [Both corrected role readings](new-roles.txt)

glibc 2.39 selects the GNU hash table when it is present. Its bloom and bucket determine whether it scans consecutive chain words. Without GNU hash, the loader follows the SysV bucket and linked ordinals. Its setup skips the declared SysV chain count. For an explicit version request the match also depends on the selected symbol's VERSYM index and the version record's name and hash. [Hash setup](https://github.com/bminor/glibc/blob/glibc-2.39/elf/dl-setup_hash.c#L20-L57) · [Actual lookup](https://github.com/bminor/glibc/blob/glibc-2.39/elf/dl-lookup.c#L390-L461) · [Version match](https://github.com/bminor/glibc/blob/glibc-2.39/elf/dl-lookup.c#L85-L112)

Production `0fc303b8f891d4d84fd3bd1ad39e66c73a63ab70` changes one file, `lean/Patchelf/Elf/MappedVersym.lean`, by 58 inserted and two removed lines. The acquisition combines existing symbol counts and relocation demand with a bound on lookup-reachable ordinals. For GNU it can stop immediately on an all-zero bloom or all-zero bucket array. From the largest nonzero bucket start it walks to the first terminal word. Any earlier start either terminates sooner or passes through that start. SysV follows every bucket, sharing completed runs through a hash map. Revisiting a symbol in the current run detects a cycle. The acquisition bounds symbol ordinals by whole-file size divided by the symbol stride and reads through the existing i386 page interpreter. These are sufficient resources for this supported profile. A nonzero bloom can still yield misses; the acquired prefix can contain symbols no actual lookup inspects.

Thirteen sources were tested with three independently pinned executable builds. The corrected binary and its combined successor `c7e8e234` each preserved both guest lookup results on twelve edits. Both refused the remaining file with a cycle in an unrelated SysV bucket and preserved the existing destination exactly. The source still served both tested requests. A converging SysV chain passed. An all-zero GNU bloom with an impossible bucket ordinal returned both misses before and after. The old binary silently broke both queries for GNU-only, SysV-only and converging SysV sources. [All 39 edits, file hashes and guest results](results.json)

The split-page controls distinguish two real repairs. With an existing copy, the emitted file kept the nominal VERSYM pointer at 0x2fee and redirected its later mapped page to the copy at 0x1be. The dependency index became 31. Changing just the live pointer back to 0x2fee reversed both answers again on GNU and SysV. Without the copy the editor reused dependency index 14 for the replacement spelling, keeping the live version word at 14. These cases distinguish a real interpretation of the mapping from a check of the nominal table. Equal answers here cover these lookups on these sources. Future edits can separately affect version-definition names, hashes, order, symbol names and hash-table contents. [Page construction](split.py) · [Causal interventions](results.json)

## Replay

Run on an AArch64 Linux host with the i686 GNU binutils 2.42 and GCC cross prefix, i386 glibc 2.39 guest sysroot, and qemu-i386-static. All output goes into a fresh directory. The harness checks the regenerated input digest, before/after input integrity, lookup outcomes, actual output pointer bytes and preexisting sentinel on refusal. The optional additional executable ran the joined correction in the recorded replay.

```sh
python3 replay.py --prefix "$CROSS_PREFIX/usr" --qemu "$QEMU_I386" \
  --old "$PRODUCTION_10E" --candidate "$PRODUCTION_0FC" \
  --additional "$PRODUCTION_C7E8" --out "$FRESH"
```

For the Lean diagnostic, run this from a built production `lean/` directory on both commits with the same two inputs. Each file yields one record per selected program role.

```sh
lake env lean --run "$PACKET/Roles.lean" "$FRESH/alias2.so" "$FRESH/alias2-copy-candidate.so"
```
