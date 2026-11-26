# Dependency replacement that preserves the original dynamic string pool

An old index can denote the empty string or a suffix of another entry. Copying
all `DT_STRSZ` original bytes before appending a new spelling preserves every
successful lookup at an old index, independently of which reader supplies it.
The old spelling remains present in the resulting file. A scanner for an obsolete
package prefix or a program that reads the numeric operand observes something
different from a consumer that resolves the index to a name.
[Bounded string transport](../../GrowthEditLaws.lean#L169) ·
[String-table indices in the ELF specification](https://gabi.xinuos.com/elf/04-strtab.html)

The [22-line Lean comparison](NeededFromGrowth.lean) computes the complete
replacement from source bytes and the two names. It uses the archived RUNPATH
operation to introduce the new name. On those intermediate bytes, the current
version-owner inverse restores the original path and makes the requested
dependency substitution. The intermediate file is never published. The
archived 4 KiB profile requires a unique existing RUNPATH, a uniquely mapped
dynamic pool and matching string section, a final readable LOAD without BSS,
and the bounds, alignments, budget and disjointness in its admission predicate.
The resulting LOAD can map previously unmapped file trailer bytes.
[Input reader](../../GrowthElf.lean#L101) · [Placement and admission](../../GrowthEdit.lean#L28) ·
[Role inverse](../../../../theory/ElfTheory/VersionEdit.lean#L10)

The archived execution import graph has 13 local modules and 2,157 physical
Lean lines. Its original-source proof graph has 23 modules and 4,095 lines,
including the execution modules and excluding Mathlib. The current version
reader and role inverse are additional dependencies of the comparison. The
archived theorem derives the new pool address, size, LOAD and section readings
from the original plan. The current inverse requires feasible assignments on
the staged bytes. There is no theorem that derives that second premise from the
original, or that equates the two readers on every admitted input.
[Archived original-source theorem](../../GrowthAllocationClosure.lean#L156) ·
[Current feasibility premise](../../../../theory/ElfTheory/VersionEdit.lean#L43)

Run from the repository root with the theory built and Lean 4.36.0-rc2 on PATH. The Lean comparison used a built Mathlib at `25af27fb7047bced697eba2c9c7932584be12c21`. The 23 archived project sources are recorded together at `d5f837ade`. Omitting `--mathlib` runs the independent 64 KiB comparison.

```sh
python3 -B research/denotation/tests/growth/needed-prefix.py --mathlib ~/Packages/mathlib4
```

The [comparison](needed-prefix.py) builds two GNU-linked AArch64 DSOs and their
providers in a temporary directory. With old and new names `libold.so` and
`box`, the two changed entries in each DSO still surround `libmid.so`, RUNPATH is
`$ORIGIN`, and calling the export changes from 31 to 79. The original and
resulting string pools are elected again on the written file. The raw low-byte
subscriber changes from 42 to 133 on A, and from 94 to 185 on B. The 4 KiB
Lean policy grows A from 67,584 to 70,537 bytes and B from 67,744 to 70,589.
The independent 64 KiB test policy grows them to 131,977 and 132,029 bytes.
Removing its BSS guard makes a running read of the first zero-initialized byte
return 71 on both files even though the requested calls still return 79.
[Linked inputs and readers](../../../../theory/tests/needed_wire.py#L43)

The loader pool and symbol-linked string section can share a start and have
different extents. Increasing only the original section size by one includes a
padding NUL and creates a successful section lookup at index 901 on A or 953
on B. That index lies outside the original loader pool. The comparison reads
the original and resulting section through `SHT_DYNSYM.sh_link`. The additional
lookup changes from the empty string to `box` on both accepted files while
their exports still return 79. This is a query of
the whole declared section at a supplied index. The fixture does not have an
original symbol that refers to that index.
[Section election](../../GrowthElf.lean#L216) · [Replay](needed-prefix.py)

## A live export inside the old dependency name

The same compact original went through the ordinary file command, the archived
Lean composition and pinned upstream. It is the GNU-linked 67,496-byte DSO from
`alias_case(root, "old.so")`, SHA-256
`32b31a2abd14ad75c7919f2c72c4dfbd47bd630530fd1353a948ac8d5d7df1d4`.
Its 31-byte dynamic pool starts at file offset 576. The old dependency starts
at index 13 and the callable export named `old.so` starts inside it at 16.
The archive's source conditions hold here. Index 23 names the unique RUNPATH
`$ORIGIN`. The last readable and writable LOAD has file offset 65,216, virtual
address 130,752 and equal file and memory sizes of 328. The 4 KiB placement
puts the new pool at file offset 69,632 and preserves its entire old prefix.
[Exact linked fixture](../../../../theory/tests/replacement_command.py#L21) ·
[Archive source conditions](../../GrowthEdit.lean#L81)

The fixed-size command refused the absent spelling `box` and preserved the
previous output. The archived composition produced a **69,667-byte** file,
with `box` at index 31. Upstream produced a **132,281-byte** file. On the same
provider installation, both accepted outputs changed the provider call from
31 to 79 and still resolved `old.so` to the function returning 46. Here the
original geometry admits a working replacement after fixed-size refusal. The
source theorem for the complete composition remains open. [Three-command replay](needed-prefix.py)
