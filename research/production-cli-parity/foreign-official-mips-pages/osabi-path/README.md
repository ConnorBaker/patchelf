# Foreign OSABI and search-path SET in one command

The two upstream flags have a fixed evaluation order. Upstream prints the original OSABI, resolves and applies the requested OSABI, prints the current path, then applies the path request. Reversing the argument order gives identical results. The gABI assigns byte 7 to the operating-system or ABI-specific ELF extensions in use. Byte 8 is a separate ABI version. Writing byte 7 makes no assertion about compatibility of the instructions, relocations, libraries or system calls with the named OS. [Upstream dispatch at 2b4b49](https://github.com/NixOS/patchelf/blob/2b4b49d36b62690860414dd127f567be4f1f3208/src/patchelf.cc#L2983-L3018) · [OSABI spelling and byte update](https://github.com/NixOS/patchelf/blob/2b4b49d36b62690860414dd127f567be4f1f3208/src/patchelf.cc#L1568-L1626) · [ELF identification in the generic ABI](https://gabi.xinuos.com/elf/02-eheader.html#elf-identification)

On the selected f400 native product both standalone operations work on the little-endian MIPS32 source. Each of the 72 grouped requests refuses at the ELF64 parser before either operation, including requests with an unknown OSABI spelling. In upstream, 64 succeed and eight give the spelling error. All failed runs preserve the preexisting destination. Upstream also prints the two original values in the order above. The grid varies shared/split DYNAMIC, ordinary/forced SET, current/shortened spelling and nine source/target OSABI pairs. Each editor runs each grouped case in both orders. The package inputs and outputs are inspected as ELF data. These tests do not execute a guest program. [Native commands, source preparation and observations](replay.py) · [Full receipt](native.json.gz)

The cause is visible in f400's `lean/Patchelf/CLI/Flags.lean`. The `classFlags` predicate at line 550 accepts the OSABI setter. The path branch at line 911 accepts the path setter. Neither accepts the combination, so line 1042 invokes `ordinaryPathOutput` and `ordinaryPathInput`. Meanwhile `classActions` at line 565 already computes the normalized OSABI and checks the one-byte write. `ClassPathSlot.setClassPath` at line 592 elects its MIPS mode and growth operations using `MipsRuntime.linuxMips32` on the buffer supplied to the setter. Its acceptance requires machine 8, ELF32 and OSABI byte 0 or 3. The ordinary foreign-file discriminator itself looks at class and endianness. [Pinned product source](../same-spelling-mode/README.md)

For the independently stored DYNAMIC with the original path spelling and requested RUNPATH, the two standalone f400 invocations give these results. A success reopens both the linked and loaded tables and sees the requested mode in each. Upstream's grouped output on this split source changes only the linked path tag. Its loaded table still has RPATH. The upstream bytes are a behavioral comparator, while separate linked and loaded observations express the package request. [Native receipt](native.json.gz)

| Original → requested ABI | OSABI first, then path | Path first, then OSABI |
| --- | --- | --- |
| System V → Linux, Linux → System V | Both succeed | Both succeed with identical bytes |
| System V → FreeBSD | OSABI succeeds, path refuses conversion | Both succeed |
| FreeBSD → System V, unknown byte 127 → Linux | Both succeed | Path refuses conversion |
| FreeBSD → FreeBSD | Header identity succeeds, path refuses | Path refuses conversion |
| System V → unknown spelling | Name refuses | A path success can precede the name error in two separate commands |

A stronger source reverses the two distinct NEEDED rows only in the linked table. The archived `split-order` variation swaps an adjacent dynamic row but in this fixture its **observed dependency list stays in the same order**. On both sources the real `classActions` on the original followed by `setClassPath` on the staged bytes produces the requested 0→3 and 3→0 retag. On the stronger source `publishPathOrNeeded` with both flags and the original file refuses because the linked and loaded strings differ. The same publisher with residual path arguments writes the exact produced bytes and reopens the intended OSABI. On 9→0 and 127→3 the grouped publisher succeeds even on the stronger source because `retainMipsRoles` skips original non-Linux OSABIs. Its acceptance there supplies no original MIPS role evidence. The actual component run records this dependence on the source chosen for publication. [Actual component calls](Compose.lean) · [Fixture and executable replay](compose.py) · [Results](components.txt)

An independent opaque program declares precisely byte 7 as its file payload. Both editors accept the identity OSABI request. Upstream also changes the byte for Linux, thereby changing the declared payload. Lean refuses that changed request with `EI_OSABI overlaps another ELF record` and preserves the destination. An arbitrary byte-7 write would lose an existing retained observation. The no-op case needs no disjointness proof. [Four standalone controls](native.json.gz)

The smallest candidate is one ordered composition. Interpret the header request on the original file and the path request on the resulting header state. Apply the existing linked and mapped path action separately to each staged ordered list. Carry the original-to-staged header write license and the path writer's frame on byte 7 into the final meaning, along with each retained original observation. Treat a named OS as a profile selector only where the corresponding reader uses it. This gives a substantive distinction between a supported spelling such as FreeBSD and a safe constructor for the path operation on that profile. Publish once with the original file for cache invalidation and unchanged-file/output behavior. Pass the residual path intent explicitly to the path-specific role checks, with the staged profile as their input. A second file write, a second metadata parser and a new MIPS placement algorithm are unnecessary. The component runs establish examples of this composition, not a general frame theorem or implementation. The independent next engineering test is a source-qualified OSABI/header step composed with the existing path result at the real flag caller, including both identity fields, both changed fields and one incompatible byte owner.

Reproduce the native receipt with `python3 replay.py --reference PATH_TO_2B4_BINARY --product-zst PATH_TO_F400_ZST`. Both executables are hash-checked. Run `python3 compose.py PATH_TO_LEAN_4_29_1 VERIFIED_F400_FLAGS_LEAN_PATH` for the component receipt. Each run regenerates its inputs and removes its temporary executable and files. No product sources change in this comparison.

## Argument order and repeat controls

Six ordinary commands ran on one prepared System V MIPS executable using upstream `2b4b49d3`, the selected `67ebc86f` editor and candidate `39196b7d`. Each success was reopened with the same editor. Each refusal preserved an existing destination. The receipt includes stdout, stderr, output hash, header byte and reopened path. [Replay driver](flag-order.py) · [Native observations](flag-order.json)

| Arguments of interest | Upstream | Selected 67eb | Candidate 3919 |
| --- | --- | --- | --- |
| Set OSABI twice, unknown ASCII then `gnu`; print OSABI | Prints original System V, writes byte 3 | Same | Same |
| Replace the first ASCII operand with `@binary` containing FF | Same success | UTF-8 error before print | Same error |
| Set path twice, print path twice, supply literal prefix `@missing` | Prints old path once, writes final `.` | Same observations | Same observations |
| Print path, set path, set OSABI, print OSABI | Prints original ABI then original path, writes both requests | ELF64 parse error before either print | Both requests succeed |
| Same group plus `--allowed-rpath-prefixes @missing` | Same successful result | Same refusal | ELF64 parse error before either print |
| Invalid OSABI in group with both prints | Prints original ABI, then reports unknown ABI | ELF64 parse error before either print | Prints original ABI, then reports unknown ABI |

In upstream `src/patchelf.cc` at `2b4b49d3`, lines 2979–3021 order the actions independently of argv order. Lines 3141–3145 and 3160–3190 replace the singular OSABI and path requests as options are parsed. Every OSABI file operand is read at that point, while allowed prefixes are literal colon-separated bytes. Prefixes filter SHRINK. The parser rejects an explicit SET/ADD conflict before dispatch.

In `67ebc86f:lean/Patchelf/CLI/FlagArgs.lean`, lines 19–30 and 130–147 prepend each parsed value and select the newest matching key. SET file operands are counted bytes, prefixes are literal, and OSABI file operands pass through the text reader at lines 48–54. A discarded invalid UTF-8 file therefore still fails. In `Flags.lean`, the tests at 550–557 and 912–925 route standalone MIPS class and path edits separately. The grouped call reaches the ELF64 route at 1032–1043. Candidate `39196b7d` removes OSABI and the two prints from the grouped path arguments, then checks `FlagArgs.ordinaryPathSet`. Its whitelist accepts debug, force-RPATH, no-sort, no-clobber-old-sections, page size and output. It excludes the inert prefix modifier on this SET. [Candidate dispatcher patch](candidate/product.patch)

To replay, supply the reference executable and the two compressed native binaries identified by SHA-256 in the receipt. The driver restores the source from Git object `471decca`, verifies its prepared digest, and compares all observations.

```sh
python3 flag-order.py --reference /path/to/reference-patchelf \
  --product-zst /path/to/67eb/patchelf.zst --candidate-zst /path/to/3919/patchelf.zst
```
