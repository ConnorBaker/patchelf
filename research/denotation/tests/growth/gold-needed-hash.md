# Must the string pool move for an absent NEEDED name?

The selected Lean editor at `7a6c9795e` refuses case 12's ordinary `--add-needed libextra.so.0` and preserves an output sentinel. On this GNU gold AArch64 non-PIE, the original string pool can grow across the start of the adjacent GNU hash table. Moving the hash and prepending the dependency changes 46 bytes in an 8,672-byte file. The requested provider becomes the first definition of the versioned import while the executable's copied C++ typeinfo remains available by versioned lookup. This placement is computed in a Python research replay. [Pinned upstream generator](https://github.com/NixOS/patchelf/blob/2b4b49d36b62690860414dd127f567be4f1f3208/tests/property-rewrite.sh) · [Construction and checks](gold-needed-hash.py)

The assignment reads the original DYNAMIC, its linked string table, GNU hash section, LOADs and stop rows. It finds a section-aligned file interval in a readable original LOAD between allocated sections, copies the 40-byte hash there, and sets both the section coordinates and DT_GNU_HASH. It extends the pool and DT_STRSZ by the new terminated spelling, assigns its index to the first NEEDED, shifts the old operands through the old stop and retains the following stop. The dynamic symbols printed by GNU readelf agree exactly. An unoccupied section interval supplies candidate coordinates. Permission to change a byte read by another consumer is a separate equation. [Source assignment and independent byte grants](gold-needed-hash.py)

| Image | File bytes | Live hash VA | Old hash / destination bytes | Both providers | Only original | Only alternate |
|---|---:|---|---|---:|---:|---:|
| Original | 8,672 | 0x400588 | 2 / 0 | 42 | 42 | exit 127 |
| Derived | 8,672 | 0x4008d8 | 97 / 2 | 73 | exit 127 | 73 |
| Pinned upstream C++ | 74,208 | 0x400588 | 2 / 0 | 73 | exit 127 | 73 |
| Broader Lean | 2,167,519 | 0x400588 | 2 / 0 | 73 | exit 127 | 73 |

Each of the last three columns was exercised under lazy and eager binding, giving 24 process outcomes. Both providers advertise SONAME `libdep.so.0` and export `dep_value@LIBDEP_1.0` under different filenames. The executable throws and catches the returned integer. A preloaded observer checks that looking up `_ZTIi@CXXABI_1.3` through the main program handle with `dlvsym` yields its original COPY address. Before main the `dep_value` JUMP_SLOT points into the executable under lazy binding and the elected provider under eager binding. At shutdown it points into that provider under both. The observer reads the hash pointer and both original addresses at both phases. Enrolling either raw byte individually at its **original** VA vetoes the derived assignment. Both ordinary growth outputs satisfy both byte demands on this source. [Phase, original-address and withdrawal assertions](gold-needed-hash.py)

Run on AArch64 Linux with glibc, GNU gold, binutils and the upstream C/C++ compilers. Supply the three editor binaries in this order.

```sh
python3 -B research/denotation/tests/growth/gold-needed-hash.py SELECTED PINNED_CPP BROADER
```

The measured binary digests were `12a254bf3b8e702e4ef87ee8d5f621c9a74b30a2c9387ed8b382ea28923587e9`, `4f3087ecf29ec684530d1f8a20f9393717c8123e36c362e839422dc794618023` and `f484a71c81f2e99300f90f7c97e8739c8c98818dfd7ee9ef330b322c1595fbf3`. The replay runs the pinned property script with seed 2085591 and 12 tested cases, enough to retain original case 12. The script embeds its temporary directory in RUNPATH. Earlier edits change which subsequent random choices the generator consumes. Adding 64 bytes to the temporary pathname preserved alignment but made case 12 fail ADD-RPATH before reaching the intended ADD-NEEDED. The replay now creates a private generator directory under /tmp with an absolute pathname of exactly 39 bytes, independently of the caller’s TMPDIR. Both temporary roots are cleaned automatically. Every virtual and file address comes from the regenerated ELF. Exact binary digests still depend on the temporary names. The corrected replay passed all 24 checks with default and long TMPDIR, and again under long TMPDIR with the rebuilt broader editor (SHA-256 `f2b0e268a83e96340abc08f9fc2f8f0fb98a8ae41c24267d175152f7b97acd35`). Whether this extra placement reduces the size of the full Lean editor remains open. [Ordinary ADD source](../../../../theory/ElfTheory/Addition.lean)
