## Which original object can follow the GNU note?

The O32 executable declares a local 32-byte object named `__abi_tag` at VA
`0x4001fc`. Its last eight bytes are immediately before the original DYNAMIC
table. The running guest reads 2 at `0x400214`. Prepending DEBUG while preserving
the entire numeric row tape and the relative row's referent forces DYNAMIC to
start at that address. Its first byte would be 21. Keeping the named note's
contents by moving it therefore cannot preserve this original-address reader.
The next byte reads zero in both files. The ordinary object reader includes the
original interval. [Object acquisition](../../../editor/Editor/Dynamic.lean) ·
[Word cancellation and the stock fixed-byte obstruction](DebugRowMeaning.lean)

The [Lean experiment](DebugNoteSupply.lean) constructs the other interpretation
from the original, treating `__abi_tag` as the contents of its elected note
section and `_DYNAMIC` as the elected DYNAMIC base. It qualifies the zero
storage at a readable LOAD's tail, copies the contiguous NOTE there, and uses
the freed eight bytes for DEBUG. It transports section symbols through the
existing reader and adjusts the two named object roles after checking their
original owners, sizes and values. Both provider DSOs declare their zero-sized
`_DYNAMIC` as SHN_ABS. Original fixed objects still constrain every issued
write through their mapped bytes. Enrolling the original ABI object as well
refuses the executable. The two libraries admit that stricter profile.
[Original capacity](../../../editor/Editor/Header.lean) ·
[Section symbols](../../../editor/Editor/SectionSymbols.lean) ·
[Page interpretation](../../../theory/ElfTheory/LoadMapping.lean)

| Input | NOTE file start | DYNAMIC file start | RX file and memory extents |
|---|---:|---:|---:|
| Executable | 0x1d8 → 0x7d8 | 0x21c → 0x214 | 2008 → 2076 |
| libfoo.so | 0x1c8 → 0x6f4 | 0x1ec → 0x1e4 | 1780 → 1816 |
| libbar.so | 0x188 → 0x678 | 0x1ac → 0x1a4 | 1656 → 1692 |

Each image keeps its file size and rounded backing layers. The main's one
68-byte NOTE remains one carrier under its nominal and five mapped readings.
GNU readelf decodes the same named packets. With both transformed providers
installed, lazy and eager binding return 46, the external debugger pointer
yields `r_version=1`, and the original registered byte at VA `0x400298` reads
124. At the proposed destination `0x4007d8` the guest reads 0 before and 4
afterward. A declared one-byte SHN_ABS reader there excludes the first placement.
An enrollment one byte later still reads zero and admits it. Giving the same
allocator a lower bound one byte later yields the next aligned placement
at `0x4007dc` and admits the original subscriber. [Native replay](debug-note-supply.py)

A subsequent bare dependency rename on the lookup-only executable refuses in
the selected editor. The broader editor and pinned upstream both retain the
68-byte carrier. Both yield exit 127 after provider withdrawal and 46 after
installation. The debugger returns 1 in both. The same original byte at
`0x400298` reads 124 after the broader edit and 5 after upstream. These results
delimit one construction on the archived versioned package. The stronger raw
object requirement rules out adoption in the ordinary editor. [Alternate DYNAMIC
placement and original package](debug-rows.md)

With the pinned project Lake on PATH and its normal targets built, run from the
repository root. The replay uses the versioned fixture already tracked and
removes its generated files on exit.

```sh
python3 research/compact-editor/mips-linkage/debug-note-supply.py \
  --selected theory/.lake/build/bin/patchelf-theory --broader editor/.lake/build/bin/patchelf \
  --upstream "$pinned_cpp" --qemu "$qemu_mipsel" --sysroot "$mipsel_sysroot"
```
