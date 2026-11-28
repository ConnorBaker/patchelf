# Who can still read the original dynamic string table?

The copied-pool trial moves the names to EOF and can place the new interpreter string inside their former allocation. A program can still read its original virtual address. The upstream MIPSel fixture maps its 133-byte string table at 0x4003a8, file offset 936. Five instructions in its original `main` now return one byte at a fixed address. The original kernel interpreter, glibc, dynamic strings, tables and code layout still serve the process. The combined request installs `/lib/ld-linux-aarch64.so.1` and `/foo:/bar:/xxxxxxxxxxxxxxx`. The test root supplies the MIPSel loader under both pathnames and its private libc in `/foo`. [Fixture, edit and guest commands](copied-pool-guest.py) · [Earlier adjacent construction](ElfPairExtent.lean) · [Copied-pool patch](copied-pool.patch)

| Guest address read | Additional declared object | Original exit | Path-only exit | Interpreter appended after pool | Interpreter written inside old pool |
| --- | --- | ---: | ---: | ---: | --- |
| 0x4003a8 | None | 0 | 0 | 0 | 47 at index 0 |
| 0x4003c3 | None | 95 | 95 | 95 | 95 at index 0 |
| 0x4003a8 | First pool byte | 0 | 0 | 0 | 0 at index 1 |
| 0x4003a8 | All 133 pool bytes | 0 | 0 | 0 | Refused, destination retained |
| 0x4003a8 | First byte beyond the proposed 27-byte string | 0 | 0 | 0 | 47 at index 0 |

Each exit repeated under lazy and eager binding. The byte 47 is the first slash in the new pathname. The earlier appended construction preserves every original pool byte in all five inputs. It produces 8,975-byte files. The successful in-pool choices produce 8,948-byte files. On each changed output the same independent reader also reopens the named, first kernel and last mapped interpreter paths, ordered dependencies, three search-path views and the complete NOTE state. Those answers agree even on the executable that exits 47. [Guest checks](copied-pool-guest.py) · [Fresh reader](RoleReadCheck.lean) · [What the original declarations suffice to establish](copied-pool-source.md)

The address in the guest's machine code is independently observable. Making its first byte a declared object lets the search choose a different location. Making the entire pool a declared object excludes every in-pool location, while appending still works. On the registered one-byte input the contract therefore admits a compact file. On the full-pool input the same contract needs access to another storage location. [Source theorem and 107 eligible starts](copied-pool-source.md)

Repeat the same compound request on the 8,948- and 8,975-byte first-byte guests. Pinned upstream succeeds quietly and publishes the input bytes exactly. With all three print flags it emits interpreter, RUNPATH and dependency and publishes the identical file. The trial refuses both inputs, retains the destination sentinel and prints only the interpreter when all three prints are requested. This distinguishes effects in the earlier interpreter phase even when the original file already satisfies every requested final name. [Ordinary command replay](copied-pool-guest.py)

The ordinary trial at native digest `0d8a554b4748edf4fc36c7d5f6025b4d1b4025926901b0602a7b5ba645d32000` passed 36 of the 75 upstream suite entries. Eight scripts changed from failing to passing. Seven used shipped architecture fixtures and one built its own executable. The selected command passed 28 and pinned upstream passed 65. The path-only and joint scope, input/output digests and retained observations matter when comparing these complete commands. [Whole-suite and cost receipt](copied-pool-suite.json) · [Build and source scope](copied-pool.md)

```sh
python3 -B research/compact-editor/armhf-interpreter-prefix/joint-placement/copied-pool-guest.py \
  --lean "$sdk/bin/lean" --trial "$trial/theory/.lake/build/bin/patchelf-theory" \
  --mipsel-runtime "$guest_tools" --upstream "$reference"
```

The original first-byte guest hashes to `933d34678f47c83e4e9942c2223a661bc4f6ee17de0c1c603358665b5f46823b`. Its path-only, prefix and separately appended results begin `40b8cbffefb62b0b`, `34da8a6173dc2f57` and `2a4747fbca55fb1c` respectively. The replay uses QEMU digest `49465d8d5688b2c0…`, MIPSel loader `48fd5c16742995e6…` and libc `12df122000c09593…`. [Runtime provenance](section-role.md#reproduction)
