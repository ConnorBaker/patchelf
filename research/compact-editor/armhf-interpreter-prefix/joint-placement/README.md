# The i386 interpreter can occupy the retired string pool

The upstream i386 command asks for two changes. On this host its interpreter pathname occupies 27 bytes including the terminator. The executable's original 19-byte pathname has one byte of padding before a live ABI note. Enlarging it in place would overwrite seven note bytes. By contrast the ARMhf fixture's 25-byte pathname has three bytes of padding and can grow in place. Both fixtures have independently selected section, program and loaded-image observations. [Upstream command](../../../../tests/no-rpath-prebuild.sh#L27-L38) · [i386 input](../../../../tests/no-rpath-prebuild/no-rpath-i386) · [ARMhf padding receipts](../padding/README.md)

The compact executable at `97205c5039a0f39f016ca8122f450bd96ed2afbb` refuses the ordinary two-option i386 call before publication. Running its RUNPATH edit alone moves the 74-byte dynamic string table to a new read-only LOAD. Both SHT_DYNAMIC.sh_link and the runtime DT_STRTAB now address the 101-byte pool at file offset 8,480. The original 74 bytes at offset 548 remain inside the first readable and executable LOAD. On this original they can hold the interpreter once all enrolled pool readers follow the new table. The first 27 bytes of this released interval suffice. The staged output is exactly as long as the ordinary RUNPATH-only output. A global size optimum has not been established. Running the existing public interpreter setter after the successful RUNPATH-only edit still refuses. [Interpreter placement](../../../../editor/Editor/Interpreter.lean) · [Staged construction and fresh elections](replay.py)

| Original resource or observation | i386 source | Compound output |
| --- | --- | --- |
| PT_INTERP and named .interp | file 308, VA 0x8048134, 19 bytes | file 548, VA 0x8048224, 27 bytes |
| PHT selected by e_phoff | file 52, eight rows | file 8,192, nine rows |
| Linked and mapped dynamic pool | file 548, 74 bytes | file 8,480, 101 bytes |
| Active dependency and search path | libc.so.6, no RUNPATH | libc.so.6, /foo:/bar:/xxxxxxxxxxxxxxx |
| A separately retained byte at original VA 0x8048224 | 0 | 47 |

The last row distinguishes two contracts. On a caller that retains that byte, the displayed placement fails even though every requested name resolves. The RUNPATH-only output retains the original zero there. A source-first allocator needs permissions for each remaining original observer when considering a range released by another edit. In this file the original pool starts with the empty string and then `__gmon_start__`; the relocated pool preserves the full original prefix. Relocating that logical resource frees its range only for the consumers that actually follow it. [Byte-level counter-observation](replay.py) · [Exact results](result.json)

The reference script uses the frozen ordinary RUNPATH operation, freshly locates the named and mapped pool, edits the newly elected PT_INTERP and .interp descriptors, clears the original pathname and writes the new one. Separate readers then check the final result. GNU readelf reports identical dynamic symbols, relocation tables, version records and notes before and after. QEMU-i386 executes the original, RUNPATH-only, and compound images with the default guest libc. Moving libc exclusively into /foo makes the original exit 127 and lets both edited images print `Hello world` with exit 0. Corrupting only the requested interpreter then makes the compound image exit 255 while the RUNPATH-only image still runs. The foreign pathname in the official request deliberately resolves to an i386 interpreter through a guest symlink. These are three concrete process executions per environment and a staged constructive comparison. [Checks](replay.py) · [Digests and outcomes](result.json)

Run the replay with these six explicit paths. The disposable guest root and all outputs are removed on return.

```sh
python3 replay.py --source /path/to/tests/no-rpath-prebuild/no-rpath-i386 \
  --editor /path/to/97205c503/patchelf --readelf "$(command -v readelf)" \
  --qemu /path/to/qemu-i386 --ld /path/to/i386/ld-linux.so.2 --libc /path/to/i386/libc.so.6
```

The script pins the editor binary and original fixture by SHA-256. The fixture is byte-identical to upstream `2b4b49d36:tests/no-rpath-prebuild/no-rpath-i386`. The result records guest loader and libc digests, binutils and QEMU versions. The interpreter and RUNPATH strings are the literal operands obtained from the shared upstream harness on this host.
