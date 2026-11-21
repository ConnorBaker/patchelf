# The existing static symbol selects the final path character

On the crossed i386 executable `one` with both selected paths changed to `$ORIGIN/b`, the static symbol table's final row already names **b**. Section 12 is SHT_SYMTAB and its `sh_link` selects section 13, a STRTAB whose file bytes start at 20,480. The global NOTYPE symbol at ordinal 7 has `st_name=29` and value 0xb004. Its complete observed name occupies file offsets 20,509 and 20,510 including the NUL. The loaded string table shares those bytes through the 4 KiB page mapping. The linked DYNAMIC instead uses section 1 at file offset 4,096. The genuine dynamic symbol `choice` uses index 1. [Reproducible original](../c326/native.py) · [Earlier fixture construction](../../../../../../../dynamic-rows.py)

Two one-byte path updates after ordinary provider replacement yield the same printed and loaded paths as the admitted output. They also rename that static symbol from b to a. All of `checkSetStringRoles`, the object-value comparison and `MappedRequirements.rolesMeaning` pass on this concrete output. Those successful observations do not imply preservation of the static symbol's name.

The alternative uses the same ordinary provider replacement, writes the linked path's last byte at 4,125, and sets only the mapped RUNPATH index at 0x6f60 to 31. The mapped pool has declared size 64. Its bytes 31 through 40 are nine X bytes and a terminating NUL. They accept the requested `$ORIGIN/a\0` while the old suffix b remains in place. In the linked pool of size 41, index 31 instead names the new provider VER_2. This constructed output retains static symbol b, and QEMU calls the new provider in lazy and eager mode. With the old library withdrawn the guest returns 88; with only the old library present it exits 127. The result is a concrete realization on this source. The production fallback and its source-qualified composition are separate work.

| Original selector | Write linked final a | Write mapped final a | Rewrite mapped final b | Write new mapped path at 31 |
|---|---:|---:|---:|---:|
| Genuine static ordinal 7 at 29 | pass | refuse | pass | pass |
| Static ordinal 7 at old NUL 30 | pass | pass | pass | pass |
| Static ordinal 7 at 31 | pass | pass | pass | refuse |
| Static ordinal 7 at following NUL 41 | pass | pass | pass | pass |
| Genuine static index 29 and dynamic ordinal 1 also at 29 | refuse | refuse | pass | pass |

The last row makes the linked dynsym name relevant independently of the mapped one. The separate-index output still passes the package projection there, but its nominal dynsym spelling changes. For all five inputs the reported licenses come from the actual `NeededReplacement.spellingWindow` plus `spellBytes` on the original. This exercises only the name windows; the placement also writes a DYNAMIC index and its complete eligibility requires the other reached original resources. [Probe](Probe.lean)

The source law already exists. `NeededReplacement.spellBytes_useful` supplies `emit_read` for every licensed protected first-NUL window. The more specific `VersionNameUse.retained` states exactly that the original successful lookup survives an overlapping write with equal byte values. Its hypotheses quantify over an arbitrary bounded pool, index, name and write/read lists. To lift it to a full symbol reader one must re-elect the same symbol name index and string-table binding or prove their coherent replacement. The narrower `role.symbols.exports` projection concerns the runtime role. [Generic lookup theorem](../../../../../../../../../installed-nix-version-needs/new-spelling/runtime-version-offsets/occurrence-resources/VersionNameUse.lean)

Replay with `python3 replay.py --repo REPO --lean LEAN --interfaces C326_VM --qemu QEMU_I386 --loader LD_LINUX`. The input and two providers come from the pinned Git archive. The program reads both section-table bindings, runs the reached c326 functions, invokes GNU readelf on each original and candidate, and checks six QEMU executions. The replay's edits construct counterfactual outputs without modifying production. [Replay](replay.py)
