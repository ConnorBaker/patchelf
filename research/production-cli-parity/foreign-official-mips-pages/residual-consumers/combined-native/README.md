# Occupied MIPS path growth through the native command

The ordinary native editor at c6c9dc6c4f3c452ec108cc8629dccb12fbd0ecbd preserves known dormant string references when it needs to allocate a new path. On the versioned MIPS32 executable with an occupied pool-growth gap, a dormant NEEDED pointing to the old spelling now produces a 136,956-byte file that retains both the new active path and the old spelling. The submitted destination stays untouched on the active unsupported-tag refusal.

The source combines the stationary first-terminator change at ded11872 with selective use of the existing aligned file insertion and an ordered read of physical residual words and their four known string fields. Relative to the 35e6 native parent this adds 12 physical and 11 nonblank lines. The 105 project modules reachable from Main total 29,850 physical and 26,780 nonblank lines. Both cuts additionally import the same two Cli modules.

## Normal commands and file effects

The 12 original MIPS files were each edited with 35e6, pinned upstream C++ and the combined native. Each of the 12 original guests and all 28 successful outputs returned 46. All 11 accepted candidate files passed fresh requested-role, version, symbol, object and runtime-relocation checks. The following distinctions are visible in [the complete record](cases.json).

- For the occupied gap, dormant unknown tags permit a stationary 71,420-byte output identical to upstream. Moving the unsupported tag before DT_NULL causes the combined command to refuse and preserve the destination sentinel. Upstream accepts that active tag.
- Occupied dormant NEEDED, SONAME, RPATH and RUNPATH aliases require an allocation to retain the elected old string. Each accepted file preserves every physical post-terminator row and the full referenced spelling. For the SONAME suffix, index 206 still denotes `nonexistent`. The combined editor clears the adjacent unreferenced slash at 205 while upstream leaves it there. Requiring every original byte of the containing string would exclude this working placement.
- With a free gap, 35e6 already succeeds on the dormant unknown and NEEDED fixtures. On the unknown fixture the new path occupies the original slot. On NEEDED the new editor keeps `/nonexistent` at the referenced index in its 71,420-byte file; upstream retains it in a 136,956-byte file. The previous Lean editor left an empty string at that index.

This measures the forced SET operation and the selected physical and loaded readers. Other flag combinations, arbitrary private-tag references and a universal public source-admission theorem are separate questions.

## Reproduce

Use Lean 4.29.1 and the pinned Cli dependency from the selected revision. Build `lake build patchelf` in its lean directory. From the same Lake environment, make the reader command invoke `lake env lean --run /absolute/path/to/Observed.lean "$@"`. Run the script with the verified prior editor, new editor, upstream patchelf (2b4b49d36b62690860414dd127f567be4f1f3208), QEMU MIPSel and its MIPS glibc sysroot.

```sh
python3 replay.py --repo "$REPO" --baseline "$PARENT" --candidate "$EDITOR" \
  --upstream "$CPP" --qemu "$QEMU_MIPSEL" --sysroot "$SYSROOT" \
  --reader "$OBSERVED" --out "$REPORT"
```

Source and providers are recovered from Git commit 471deccaf2e2c6344b50fc0fc80c771932776da5. The recorded parent SHA-256 is e3612b6fe7bfb6bfb5a0184458f18ed5eb081308cf9c780be644a4aa64616970. The new native SHA-256 is 7ef52a1713172ca365539b3843a16e7b5135441369f52bb14791913b28ee8d3c. The executable is retained in the verified-native cache under that digest.

The measured build reused seven unchanged transitive module closures and their objects. It compiled the other 100 Lean modules from source, reusing 22 objects with matching generated C and compiler options. The old compiler trace named a retired SDK path, so the build normalized the sysroot to the installed exact SDK. The Main object was compiled with the package's actual `-Dlean_setup_args=patchelf_setup_args` before the released link. The native entry's call was verified from disassembly. A literal non-UTF-8 process operand also reproduced 35e6's exact file and raw printed path. [Raw argv control](argv.json)

The [binding record](bindings.json.gz) includes individual source, generated C, IR, object, olean and transitive import digests for all 107 modules. The independent [audit](audit.py) checks Git sources, on-disk artifacts and compiler-reported imports; the [graph](verified.json) records the observed edges. The historical stationary-only VM results remain in the separate 2e7d5dda packet.
