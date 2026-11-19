# Compact cache feasibility on the 16 MiB BSS fixture

On the recorded 73,112-byte AArch64 input the existing
`ProgramTablePlacement.findPlacement` selects file offset and object address
`0xae8` for the 616-byte program table. It extends the last 621 bytes of the
first RX LOAD to `0xd50`, within its original final 4 KiB page. The table
lands in previously zero, unclaimed file space. The cache note stays in a
separate read-only LOAD with its upper virtual address and compact file
coordinates. The isolated witness is 134,584 bytes. The selected production
52c4f01 emits 16,977,336 bytes; upstream C++ emits 199,785 bytes.
[Source and emitted headers](observed.json), [existing placement](../../../lean/Patchelf/Elf/ProgramTablePlacement.lean)

C++ keeps its PHT at `0x40` and relocates intervening records. The production
Lean constructor instead allocates both PHT and note at the high LOAD's
file/virtual displacement. Sliding that whole LOAD down to file offset
`0x20000` alone would make the ELF image-base expression name `0x20000`
while the covering LOAD maps the PHT to `0x1030000`. Older QEMU linux-user
computes AT_PHDR from the former expression. Rehoming just the table into
the common-displacement RX tail restores agreement. The fresh note's physical
offset may vary independently of its high VA. [Placing source and requested
PHT observations](../../../lean/Patchelf/Elf/ProgramTablePlacement.lean),
[earlier loader fixture](../../../lean/tests/cases/54-cli-set-rpath-relocate-pht.sh)

On native 4 KiB AArch64 Linux, all four executable inputs printed “Result is
46” and exited 46. A constructor compared the entire auxv-selected PHT to
the on-disk table and to the dynamic linker's view. It verified read-only
RELRO and writable BSS, and read all 16,777,216 zero bytes of the source's
`buf` symbol. The witness's PHT retained the source's RX permissions. The
144 cache note bytes match C++ and production Lean. This is a source-specific
feasibility demonstration. The compact file-coordinate staging is a research
witness, and this comparison does not exercise a 64 KiB kernel.
[Native observations](observed.json), [runtime checker](observe.c)

For replay use the identified path-prepared file and the two cache outputs in
the parent directory, with the names and hashes recorded in the JSON. Run
`python3 stage.py`, then `lean --run Witness.lean` against the 52c4f01
production build. The staging step borrows the compact physical LOAD offset
from the real C++ output. The Lean step calls the existing allocator once
and emits the selected header and program rows. Compile the observer as a
shared library and set LD_PRELOAD to it when running the four ELF files with
the original fixture libraries available. [Staging](stage.py), [actual Lean
call](Witness.lean), [cache inputs](../cache-edit-resources.json)
