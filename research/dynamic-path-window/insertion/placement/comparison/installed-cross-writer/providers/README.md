# Do the two relocated programs bind a real symbol to the elected provider?

Yes, on the two tested AArch64 installations. glibc binds an actual import in each original executable to the system library, and the same import in each edited executable to the library in its private RUNPATH directory. The private copies are byte-identical to their respective system providers and have distinct inodes. These four bindings complement the earlier empty GNU lookups on the main executables. [Actual binding lines, binary digests, candidates and controls](results.json) · [Executable comparison](../README.md)

| Executable demand | Actual defining candidate in both provider copies |
| --- | --- |
| Bluetooth, undefined symbol 57, `bluetooth_client_get_devices`, VERSYM 1 | Index 228, global default-visible FUNC, .text, value 0xe7c0, size 136, VERSYM 1 (unversioned global). |
| apt, undefined symbol 53, `_Z11InitSignalsv@APTPRIVATE_0.0`, VERSYM 3 | Index 462, global default-visible FUNC, .text, value 0x29bd0, size 32, default export `_Z11InitSignalsv@@APTPRIVATE_0.0`, VERSYM 2. |

The apt consumer and provider encode the same version name under **different local indices**. Numeric VERSYM equality across objects would give the wrong answer here. For each of four provider files, the existing Lean `readBoundary` selects the actual DYNAMIC, symbol and hash tables from that file. Both its raw `gnuQuery` and its stricter `checkedGNU` return the unique row listed above under an all-eligible predicate. The Lean reader prints every non-section-index byte represented by its selected symbol, its resolved name, and the section role. The independent reader verifies ELF type, binding, visibility, value, size, versioned name and raw section-linked VERSYM word. Version filtering in this experiment comes from glibc and the independent record; the Lean eligibility predicate alone supplies no version-specific decision. [Lean client](Provider.lean) · [Version readback and glibc clients](replay.py)

With `LD_BIND_NOW=1 LD_DEBUG=bindings`, the actual loader names the original/edited executable, the defining DSO and, for apt, the version. Each reported defining path resolves to the expected inode. apt's `--version` exits zero. Both Bluetooth `--help` invocations exit one in this headless environment after binding. As separate controls, each matching library handle returns the symbol with `dlsym`, and `dladdr` identifies that same defining inode, symbol name and object-relative value. A missing name returns null. For apt, `dlvsym` with `APTPRIVATE_0.0` returns the same address and a nonexistent version returns null. These are two selected executable import bindings. [Measured results](results.json)

Reproduce with the source-consistent imports and SDK used for the [cross-writer comparison](../README.md), and the original binaries and private package layouts whose hashes appear in the receipt. Supply a fresh output filename.

```sh
python3 replay.py --lake "$LAKE" --mathlib "$MATHLIB" --imports "$IMPORTS" \
  --system-libs /lib/aarch64-linux-gnu --bin-dir /usr/bin \
  --loader /lib/ld-linux-aarch64.so.1 --bluetooth-private "$BLUETOOTH_LIBRARY" \
  --apt-private "$APT_LIBRARY" --bluetooth-edited "$BLUETOOTH_PROGRAM" \
  --apt-edited "$APT_PROGRAM" --out "$NEW_JSON"
```

The integrating reviewer repeated the two binding observations on the source and **each of the research, production Lean and upstream C outputs**. The eight ELF hashes, provider hashes and inode decisions are in the [package lookup receipt](../../real-nonempty-path/root-provider-receipt.json). Each ELF's own interpreter ran the recorded argv with an environment containing only `LC_ALL=C`, `LD_BIND_NOW=1` and `LD_DEBUG=bindings`. For each of the eight cases, the binding line names the executable, symbol and the same provider inode that the separate lookup selected. All four apt runs exited successfully. The four Bluetooth runs reached the recorded binding before exiting with status one in the headless session. [Selected binding lines and exact commands](root-cross-writer-bindings.json)
