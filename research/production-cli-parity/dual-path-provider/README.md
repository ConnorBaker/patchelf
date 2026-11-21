# Two path entries can select a different provider after forced SET

The upstream editor, selected Lean editor and standalone candidate all implement the following behavior on a generated AArch64 shared library. The application loads a consumer from its own directory. Three directories each provide the same needed SONAME and export `answer`, returning 11, 22 or 42. Every editor receives the same `--set-rpath newpath` request. Each label below is the actual directory named in glibc’s binding of `answer`. [Fixture and replay](replay.py) · [Native digests, raw entry order, print and binding observations](results.json).

| Original path order | Source lookup | Ordinary SET | Forced SET |
| --- | --- | --- | --- |
| RPATH firstPATH, RUNPATH secondPATH | secondPATH (22) | newpath (42) | newpath (42) |
| RUNPATH firstPATH, RPATH secondPATH | firstPATH (11) | newpath (42) | secondPATH (22) |

For the bottom-right case each editor changes the first row to RPATH with spelling `newpath` and retains the later RPATH with spelling `secondPATH`. Each editor prints `secondPATH`. The program returns 22. Removing that provider while leaving the `newpath` provider in place produces exit 127. All twelve edits retain two path entries. Upstream’s scan remembers a row for each tag and prefers RUNPATH as the active string. Its forced conversion changes the selected RUNPATH row in place. [Upstream scan and tag conversion](https://github.com/NixOS/patchelf/blob/2b4b49d36b62690860414dd127f567be4f1f3208/src/patchelf.cc#L1837-L1898).

This distinguishes three possible contracts for the ordinary ELF64 caller. Reproducing upstream occurrence selection explains the twelve results. Requiring exactly one path row would exclude all twelve. Requiring the actual package search to reach the newly named directory would exclude the bottom-right case. The existing single-path i386 theorem has a narrower source domain. A formal API extending it to this ELF64 family needs to say which observation its caller requests. [i386 package equation](../foreign-official-mips-pages/osabi-path/nonmips/composed-i386/source-assessment/direct-construction/normal-product/semantic-stage/package-set/shared-action/README.md).

The replay requires a little-endian ELF64 Linux host with GNU-style linker options, `cc`, Python 3.11+, glibc binding diagnostics, and paths to the three named editors. It builds the app and its three providers in a temporary directory. Searches run with only the C locale and glibc binding diagnostics in the environment. The recorded platform was AArch64 with glibc 2.39.

### Two occurrences of the same tag

On the same three-provider package, both original RPATHs and both original RUNPATHs select the second provider (exit 22). Forcing two RUNPATHs to RPATH leaves the first RUNPATH pointing to firstPATH and writes an RPATH pointing to newpath. The C++ reference, selected Lean product 0834265e and candidate 12b5c9f2 all print firstPATH and bind its provider (exit 11). Withdrawing that provider makes startup fail (127) while newpath still contains its provider. The other three request/source combinations bind newpath (42). This gives another concrete reason to keep occurrence selection in the upstream-compatible request. Run the script with the editor binary paths as positional arguments. [Replay](same_kind.py) · [All twelve comparisons and editor hashes](same-kind.json).

Setting the **already printed text** can change which provider an existing program calls. With two original RUNPATHs all three editors print secondPATH, and forcing that same text changes only the selected entry's mode in the observed path rows. The first RUNPATH then wins. The application returns 11 instead of 22. Withdrawing firstPATH fails despite the second provider remaining installed. All three other same-text combinations keep returning 22. Run the same script with `--reuse-printed`. [Twelve same-text results](reuse-printed.json).

### Why an active pathname cannot be the whole model

Let `observe` report the active path tag, printed text and provider reached by the package. Two originals have the same ordered tag kinds, the same active RUNPATH secondPATH, and the same provider returning 22. Both receive the same forced SET to secondPATH. The only source difference is the first RUNPATH's string index. In one file it names firstPATH, in the other it names secondPATH. After the edit the first file calls firstPATH's provider (11), the other calls secondPATH's (22). Thus no function of that original observation and request alone can predict the final observation of upstream SET on both files. Retaining the earlier ordered occurrence suffices to explain this pair. The comparison covers the C++ reference and both Lean executables. Re-run with `--reuse-printed` and with `--reuse-printed --share-names`. [Distinct original spellings](shadow-different.json) · [Shared original spelling](shadow-same.json).

### A later command exposes string sharing through the package loader

Two AArch64 consumers have identical ordered tagged spellings. They differ only in the RUNPATH value field: it selects either a second copy of `libdemo.so` or the copy used by NEEDED. Each runs with the same three providers and a fixed loader environment. The table reports the actual return values of `answer()` observed through the application. Upstream master `2b4b49d36`, selected Lean `ceeccc32` and candidate `298e41ad` give identical path rows, printed path, glibc binding and process exit at every step.

| Original path rows | Initially selected references, separate / shared | Subsequent commands | Separate copy | Shared copy |
| --- | --- | --- | --- | --- |
| RUNPATH libdemo.so, RPATH old | 1 / 2 | SET x, FORCE SET x | 22 → 42 → 11 | 22 → 42 → 42 |
| RUNPATH libdemo.so, RPATH old, RUNPATH old | 1 / 1 | FORCE SET old, SET x, FORCE SET x | 11 → 22 → 42 → 11 | 11 → 22 → 42 → 42 |

The first ordinary SET fits the selected spelling. On the separate allocation upstream overwrites it, retaining the other remembered path’s text. On the shared allocation it appends and retargets both remembered path entries. After forcing the same text, the later RPATH wins and the loader binds either `old/libdemo.so` or `x/libdemo.so`. In the three-command case the initially selected last RUNPATH even has the same reference count on both originals. Its same-text conversion exposes the earlier occurrence. A single selected sharing bit can inform one SET but cannot carry the information required by a sequence. Read each intermediate file or prove that a richer observation predicts that reading. A public promise of upstream package behavior on this family can distinguish the two layouts; the experiment does not prescribe their numeric offsets.

Run `python3 -B alias_sequence.py UPSTREAM [LEAN_SELECTED LEAN_CANDIDATE]` with the pinned upstream binary first. The runner builds and discards a local unversioned package per editor and case, counts references in its symbol and dynamic tables and checks upstream outcomes. The archived comparison includes all three editors. [Reproducer](alias_sequence.py) · [Results and binary hashes](alias-sequence.json) · [Upstream election and mutation](https://github.com/NixOS/patchelf/blob/2b4b49d36b62690860414dd127f567be4f1f3208/src/patchelf.cc#L1836-L1950).

### Re-electing named sections after the tag write

The same-text FORCE changes byte 29 to 15 in the selected RUNPATH tag on these ELF64 little-endian inputs. Stretching the section-name string table over that byte leaves the first DYNAMIC and named `.dynstr` indices at 10 and 4. With all used names outside the byte, every section name agrees. Point one other section name at the byte, and that name changes from hex 1d to 0f while both selectors still agree. Upstream publishes that one-byte change, and the application switches providers from 11 to 22. Both Lean executables refuse and preserve the source. These overlapping section fixtures fall outside gABI section validity, even though the loader runs them. [gABI section conditions](https://gabi.xinuos.com/elf/03-sheader.html) · [Fixture and exact outcomes](retag-section-names.json).

A third input keeps the name table in its original location. It gives the nonallocated `.comment` PROGBITS section size zero and an offset strictly inside the selected tag word. Its byte support is empty. Upstream again publishes exactly the tag change. Both Lean executables refuse for overlap and leave the source unchanged. The gABI permits empty sections. On these values the existing ordered-endpoint test is stronger than disjointness of file bytes. This case concerns file-backed sections with zero size. The separate permission and alignment rules for memory segments still apply. Run `python3 -B retag_section_names.py UPSTREAM [LEAN_SELECTED LEAN_CANDIDATE]` with the same tools and host as the package sequence. [Replay](retag_section_names.py) · [Exact observations](retag-section-names.json).

### Section support and the active DYNAMIC table

A single-RUNPATH control distinguishes two errors in the ordinary FORCE command. Its file header declares 272 bytes for DYNAMIC. The first DT_NULL ends at byte 208 relative to the table. The only varied section is an unallocated PROGBITS section.

| Test section | Candidate 298e41ad | Actual file support |
| --- | --- | --- |
| Empty at 0, 208, 271 or 272 | Publishes | Empty |
| Empty at 1 or 207 | Refuses and preserves input | Empty |
| One byte at 1 or 207 | Refuses and preserves input | Shares one declared byte |
| One byte at 208 or 271 | Publishes, changing only the path tag | Still shares one declared byte in the output |

The C++ reference publishes all ten. Both source and result run in every published case. Root decoded the two **output** section headers independently. Published outputs still declare 272 DYNAMIC bytes. The 912 predicate uses `Section.encodedSize`, which here counts the decoded entries through DT_NULL. This yields the correct stop for decoding names but drops the inactive suffix when interpreting the file layout. Changing just the empty-span inequality fixes only one direction. Check the disjointness of **declared file-backed bytes** when promising gABI section validity. Keep the active-row interpretation for the path request. [Executable replay](empty_section_positions.py) · [Results, output extents and unchanged-file checks](empty-section-positions.json) · [gABI section header and size](https://gabi.xinuos.com/elf/03-sheader.html#section-header-table-entry).

### Relocating a copy of installed Nix Bash

For the installed AArch64 Nix Bash 5.3.20, SET to `$ORIGIN/../lib` makes glibc select the package copies of libc and libdl. Moving the directory containing `bin/bash` and `lib` preserves both selections relative to that directory. The executable retains its absolute Nix store interpreter. The replay checks its actual version and records the two resolved library paths with an otherwise empty environment.

We compared the installed single-RUNPATH file with a copy having a second RUNPATH at the same original string index. After SET and the directory move, forcing RPATH **with exactly the currently selected spelling** preserves local resolution on the single occurrence. On the duplicate, it exposes the earlier store RUNPATH. Both libraries then resolve back to the store even though Bash still runs and its version output is identical. Upstream master and candidate 298e41ad agree. Thus preserving the visible program output or storing the requested bytes somewhere in DYNAMIC is too weak to certify a relocatable-provider request. A caller asking for ordinary upstream FORCE can legitimately get this different result.

Run `python3 -B installed_bash.py NIX_BASH UPSTREAM LEAN_CANDIDATE` with the source hash and AArch64/glibc environment recorded in the results. Each editor receives a fresh copy. Both temporary packages and libraries are removed at exit. The test covers two libraries on this installed program with its interpreter still available in the store. [Package replay](installed_bash.py) · [Exact readings and hashes](installed-bash.json) · [Certified source conditions on the duplicate](../../lean-api-audits/ordered-edit-observation/retag/validity/nix-bash.json).


### Checking the ordinary interpreter and path commands on the same file

The compiled AArch64 executable declares a 512-byte DYNAMIC section. Its first NULL ends at byte 448. Placing a one-byte nonallocated section on DYNAMIC byte 511 leaves the guest runnable with exit 42. On that same original, `5854b9385` refuses a same-text RUNPATH-to-RPATH edit and leaves the supplied destination untouched. An equal-width interpreter change from `/lib/./ld-linux-aarch64.so.1` to `/lib///ld-linux-aarch64.so.1` succeeds, preserves the overlap and the guest still exits 42. This direct native ELF64 interpreter caller uses typed geometry with the special inactive-segment policy. Both commands succeed on the clean source and the zero-width control. [Reproducer](interpreter_geometry.py) · [All 27 native outcomes](interpreter-geometry.json).

Shortening the interpreter to `/lib/ld-linux-aarch64.so.1` also succeeds. Its Lean output no longer contains the overlap. The first test incorrectly expected every successful edit to retain the original overlap. Reading both section declarations on each output revealed that the shorter case had taken a different realization. Upstream preserves the overlap in these three edits. Selecting declared support as a publication condition deliberately excludes such outputs. The condition concerns the emitted ELF section bytes. The tag reader and kernel interpreter have their own observations. [gABI section layout](https://gabi.xinuos.com/elf/03-sheader.html) · [Output and guest measurements](interpreter-geometry.json).
