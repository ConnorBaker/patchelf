# Public dependency listing and file actions

A fresh Git archive of `dddfd3e8ff7a36963247fffe8920ee9b97792136` built native SHA-256 `a6708e5387e4040dd034ac4eded25a188ef666ab1f521330b5ebb0cfc69aad19` with Lean 4.36.0-rc2 on AArch64 Linux. The previous release was `ceb7cec46`, native `5bbb6bd5`. Pinned C++ `2b4b49d36`, the previous release and the new release each ran on restored fixtures from the same upstream build. [Source, tools, command outcomes and stream bytes](result.json.gz) · [Individual scripts](../../../../../editor/tests/upstream-suite.json)

| Original GNU package or file operation | New command and actual package |
|---|---|
| Named string pool says `libother.so`, runtime uses `libfirst.so` | Prints `libother.so` then `libkeep.so`, matching upstream. Loading the library returns 22 on all six initial layouts. The previous command printed `libfirst.so`. |
| Repeated NEEDED rows before a stop or section exhaustion | Prints `libkeep.so`, `libfirst.so`, `libkeep.so` in order. Upstream agrees. The previous release refused both originals. |
| A later string index fails | Upstream and the new command return 1 after emitting the exact prefix `\nlibfirst.so\n`. The previous command emitted zero bytes. On the two-file print-and-edit, the first file's ABI change survives, and the failing file keeps its original bytes and mtime. |
| Named pool says `libother.so` in a DSO with an existing resolution note | PRINT plus REMOVE of `libother.so` leaves the joined editor’s entire file and live provider value 22 intact. The query prints the named dependency; the semantic REMOVE sees no such runtime dependency. Upstream removes a row and the note, leaving the output unable to resolve `package_value`. |

A working file also **loses one prior query success**. GNU objcopy can rename the `.dynamic` section of the installed `/usr/bin/true` to `.package.dynamic`; the result still runs. The previous release printed its two loaded dependency names. The new editor and C++ refuse because the named `.dynamic` lookup fails. All three editors publish a runnable file for bare `--set-os-abi Linux` on that source. Adding `--print-needed` makes the new editor and C++ fail with empty stdout and leaves an existing mode-0751 output sentinel unchanged. The old editor publishes in both invocations. Renaming only `.dynsym` keeps all three queries successful. Renaming `.dynstr` makes all three refuse, and the new diagnostic matches C++. On the unmodified installed Nix Hello, Conda zstd and Conda libzstd, all three queries agreed byte-for-byte. [Named dependency comparison](../../../needed-listing/README.md) · [Raw stdout, diagnostics, file and guest results](result.json.gz)

The maintained suite on this exact source passed with **611 Lean invocations, 373 C++ invocations, 236 readelf calls, 10 Nix NAR scans and 98 QEMU runs** (33 i386, 29 ARMhf, 20 ARM big-endian, 16 AArch64 big-endian). The new reader adds seven invocations per editor. Seed 2085591 gave C++ 65 passes, zero failures and 10 skips. Each Lean release had 63 passes, two failures and 10 skips. The two failures remain `invalid-elf.sh` and the raw count in `shared-rpath.sh`. All 147 paired property operations matched on complete bytes, mode, status and both streams. All 97 successful edited processes per side printed 42. The 16 upstream foreign prebuilt inputs matched their earlier complete standalone and compound output hashes. Separate historical IA64, Alpha, MIPS, SPARC, SH4 and PowerPC loader experiments were outside this rerun. [Upstream inventory](../../../../../editor/tests/upstream-suite.json) · [Maintained query, ordering and failure assertions](../../../../../editor/tests/comparison.py)

Private copies of installed Nix Hello and Conda zstd ran after moving the package and changing its flagged RUNPATH. The interpreter, NAR-reference and 15,000-byte zstd roundtrip controls passed. RUNPATH, versioned dependency, SONAME and NODEFLIB provider/withdrawal cases also passed. For arbitrary POSIX bytes the joined release and the previous release gave identical records across raw filenames, partial multi-file publication, the unvisited third file, both map/filename diagnostics, modes, cached descriptors read inside the process and provider withdrawal. The real provider returned 37 for byte `ff` and 53 for the UTF-8 replacement spelling. [Raw file action reproducer](../../whole-suite/multi_cache.py) · [Byte paths and moved providers](../../replay.py) · [Transformer and error propagation](../README.md)

The section-name control uses ordinary binutils on an owned temporary copy. Use `--output` with a pre-existing private destination to check the joined print-and-edit failure boundary.

```sh
objcopy --rename-section .dynamic=.package.dynamic /usr/bin/true "$WORK/renamed"
"$WORK/renamed"
"$EDITOR" --print-needed "$WORK/renamed"
"$EDITOR" --set-os-abi Linux --output "$WORK/bare" "$WORK/renamed"
printf sentinel > "$WORK/printed"
chmod 751 "$WORK/printed"
"$EDITOR" --print-needed --set-os-abi Linux --output "$WORK/printed" "$WORK/renamed"
```
