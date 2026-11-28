# Dependency replacement that preserves the original dynamic string pool

An old index can denote the empty string or a suffix of another entry. Copying
all `DT_STRSZ` original bytes before appending a new spelling preserves every
successful lookup at an old index, independently of which reader supplies it.
The old spelling remains present in the resulting file. A scanner for an obsolete
package prefix or a program that reads the numeric operand observes something
different from a consumer that resolves the index to a name.
[Bounded string transport](../../GrowthEditLaws.lean#L169) ·
[String-table indices in the ELF specification](https://gabi.xinuos.com/elf/04-strtab.html)

The [Lean comparison](NeededFromGrowth.lean), originally 22 lines at `7e3de91ee`, computes the complete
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
including the execution modules and excluding Mathlib. Across the complete current joined driver, the 53-line entry, archive, shared theory and existing editor readers total 4,172 project Lean lines in 30 modules. Including the emitted-pool and resident-role proof clients gives 6,462 lines in 43 modules, counting each import once and excluding Lean and Mathlib. Several of these lines run comparative controls. The ordinary executable uses a smaller graph. The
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

## Why the staged role substitution can succeed

For each role elected from the staged file, choose an index into that reader’s
own resident pool. The executable `accepts` checks that the index fits the word,
that the spelling at that index equals the requested value, and that overlapping
word assignments agree at each shared byte. It also checks that those writes
retain the source bytes in the route’s frame, the supplied trace and all of the
elected pools. Keeping the entire pools is sufficient and can rule out a valid
change to an unused pool byte. From these input checks Lean derives success of
`VersionEdit.transform?` with an empty writable pool window, same file length,
preserved trace bytes, and the requested role-tagged names on a fresh election.
The general feasibility theorem supplies the inverse construction. Transporting
original readers through the first growth stage is a separate obligation.
[Resident condition and proof](ResidentRoles.lean#L16) · [General inverse](../../../../theory/ElfTheory/NeededPool.lean) · [Fresh role readings](../../../../theory/ElfTheory/VersionEdit.lean#L34)

On the actual intermediate compact DSO, the RUNPATH operand at 65,240 reads
index 31 and the dependency operand at 65,224 reads index 13. Choosing 23 and
31 respectively restores `$ORIGIN` and selects `box`. Holding the second byte
of both operands still admits the change. Choosing the old dependency index
or the staged path index fails the spelling check. Holding either low byte
makes both the certificate and the actual empty-window operation fail on this
file. The replay compares the certified path’s output byte-for-byte with the
archived composition and runs both the provider call and the `old.so` export.
[Numeric and held-byte controls](ResidentRoles.lean#L99) · [Package replay](needed-prefix.py#L206)

## Which bytes does a shared string table require?

Two nonempty, NUL-terminated tables can share one output at the same numeric indices exactly when one is a byte prefix of the other. Every original offset has a successful reading, even inside a spelling. The first byte of each answer determines the old byte there, including the terminator of an empty spelling. Both tables must therefore be prefixes of any common answer. Lean's prefix-order law makes these two prefixes comparable. The longer one supplies the shortest retained base. Appending a NUL-free name gives an offset for that name. A resident name might already have a usable offset. Old failures may become successful lookups. ELF also permits an empty section and gives symbol index zero its own meaning. Those cases lie outside the necessity theorem for nonempty terminated tables. [Executable choice and proof](../../../../theory/ElfTheory/PoolExtension.lean) · [Lean prefix law](https://github.com/leanprover/lean4/blob/v4.36.0-rc2/src/Init/Data/List/Sublist.lean) · [gABI string tables](https://gabi.xinuos.com/elf/04-strtab.html)

The joined experiment applies this operation to the loader's table and the table selected via the dynamic symbol section's link. It currently requires the same file origin and virtual address. For bounded slices starting there, choosing the larger extent gives the same bytes as the general prefix comparison. On the compact library, bounds of (31,31), (31,32), and (32,31) produced files of 69,667, 69,668, and 69,668 bytes. Every originally readable index in each view retained its spelling. All three results loaded the new provider and retained the overlapping export. On two other libraries, the previously changed empty lookups at 901 and 953 survived. Redirecting only the symbol section's link made the experiment refuse before publication while the original still ran. [Two readers and joined constructor](NeededFromGrowth.lean) · [Package controls](needed-prefix.py)

The file proof starts with the archived grower's admission on its own input. It reopens the pool on the emitted ELF using the archive's selector and the editor's bounded string lookup. It derives the copied prefix, the new name and every successful lookup in any original extent covered by the copy. The guarded two-word normalization preserves the chosen original pool bytes. Applying the result to both original readers still requires the normalized archive reader to elect the same start and the joined length, and its growth admission must hold. The resident-role proof separately derives successful substitution on a given stage from the proposed index encodings, their resident spellings and agreement on protected bytes. On the compact stage, the changed dependency selects index 31 and the retained RUNPATH selects 23. A complete command theorem still needs to transport the original selectors, subscribers and operands across both stages. [Emitted-pool law](GrowthPoolMeaning.lean) · [Resident-role certificate](ResidentRoles.lean)

## Which file can realize the readings?

All four alternatives below used the same 67,496-byte compact source, preserved the callable `old.so` returning 46 and changed the provider from 31 to 79.

| Construction | Output bytes | What the live readers established |
| --- | ---: | --- |
| Copy the pool to the end of the first LOAD's original contents | 67,496 | Every old string index survives. A mapped byte at VA 817 changes from 0 to 99. |
| Move the single active RELA record eight bytes and extend the pool in place | 67,496 | Every old string index and every program header survives. VA 817 stays 0. The first byte at the old relocation address changes from 0 to 111 while the loader follows the moved record. |
| Archived 4 KiB placement with the joined extents | 69,667 | All old index readings in both 31-byte input views survive. |
| Pinned upstream | 132,281 | The updated dependency and overlapping export both resolve after the edit. |

The same-size outputs are constructive witnesses on this input. Section extents remain disjoint on disk. ELF permits inactive space between sections, but a loaded program can still read the corresponding mapped bytes. The larger string table requires zero additional file bytes for this example. With and without RUNPATH, the moved-RELA output also met every output condition in the ordinary replacement theorem on these concrete files: equal size, equal bytes at all originally retained coordinates, correctly transformed roles and an equal complete auxiliary observation. The ordinary constructor refused both sources. This locates the gap in finding a representation at changed coordinates. [Same-file pool copy](retained-address.py) · [Same-file RELA move](within-original-file.py) · [Growth and upstream runs](needed-prefix.py) · [gABI section layout](https://gabi.xinuos.com/elf/03-sheader.html)

A separate DSO exports a ten-byte object at relative VA 692 in its original string table. The archived growth and upstream outputs give equal complete values for the auxiliary query that elects objects again on each output. Both drop this original object. Selecting its address and extent on the source and interpreting that same pair through each output's own readable 4 KiB mapping distinguishes them. The archived output still reads `libold.so\0`. Upstream reads ten `Z` bytes. The running program's first-byte read returns 108 and 90, respectively. This extra retained-address contract is independent of dependency-name substitution. [Lean observation at original addresses](RetainedAddress.lean) · [Exported-pointer and fixed-address reads](retained-address.py)

Removing the unique RUNPATH from the compact file while supplying its providers through `LD_LIBRARY_PATH` preserves the original calls. The archived construction refuses. Upstream still changes the provider and keeps the independent export. Using RUNPATH as temporary storage imposes a prerequisite unrelated to dependency substitution. This working input sets a concrete requirement for a replacement-specific realization. [Pathless replay](needed-prefix.py) · [Archived layout requirement](../../GrowthElf.lean#L128)

The pathless input also separates two retention promises without changing any table extent or placement. With its search-path declaration removed, the bytes spelling `$ORIGIN` are still present at index 23. Keeping the principal role readings, the original auxiliary query and the pool boundary bytes admits writing `box` into that storage. The native calls move from (31,46) to (79,46) in the same 67,496-byte file with the same 31-byte pool. A consumer of old index 23, and a running reader at VA 599, now see `box` where they previously saw `$ORIGIN`. Restoring the RUNPATH tag on the otherwise identical source makes this projection refuse. The ordinary command's additional permission rule protects unrelated original nonzero bytes. This result gives a reason to keep the contract explicit: it changes which edits are possible, even before choosing a file layout. [Actual projection](EnrolledPool.lean) · [Both inputs and running readers](needed-prefix.py)

Run the two extra AArch64 comparisons from the repository root with the SDK and built Mathlib described above.

```sh
python3 -B research/denotation/tests/growth/retained-address.py --mathlib ~/Packages/mathlib4
python3 -B research/denotation/tests/growth/within-original-file.py --compare
```

## Does assigning a literal require the destination to name something already?

At `39c32eaf3`, ordinary changed SONAME and ADD answer **no**. The in-place and grown-pool REPLACE implementations both call the same `NeededPool.Family.realize?`. Its demand interprets a source name and applies a function to that name. A literal assignment instead supplies `some literal`. In Lean, `oldName.map (fun _ => literal)` requires a successful original read even for this constant function. The two equations disagree on a released, previously unbound operand in a running package. [Source of the inverse offers](../../../../theory/ElfTheory/NeededPool.lean#L149) · [Existing shared REPLACE callers](../../../../theory/ElfTheory/Replacement.lean#L34) · [Grown-pool caller](../../../../theory/ElfTheory/TableReplacement.lean#L82) · [Literal and source-index goals](../../../../theory/ElfTheory/Addition.lean#L137)

Take variant A of `needed_wire.fixture`, linked on AArch64 with three NEEDED entries in order (old, mid, old). Its 901-byte pool already contains `libnew.so` at 91 and 298. Change just the first DT_NULL operand at file byte 65424 to either 0 or `0xffffffff`. The two input SHA-256 prefixes were `d1da7b2667a0` and `44014f960086`. Both original calls return 31 and read 42 at the watched address. The selected native `9da622796c29` produces the following from **each** original. [Linked fixture, pool contents and live call](../../../../theory/tests/needed_wire.py) · [Three SONAME readers](../../../../theory/tests/soname.py) · [Existing positive test for the shifted operand](../../../../theory/tests/soname_choice.py#L47)

| Ordinary change | Row at old stop | Result through public and independent readers |
| --- | --- | --- |
| `--set-soname libnew.so` | (14, 91) | All three SONAME views read libnew.so, NEEDED stays old/mid/old, call and watched byte stay 31 and 42 |
| `--add-needed libnew.so` | (1, 42) | Printed NEEDED becomes new/old/mid/old, the call changes to 79, the watched byte stays 42 |

For an isolated comparison on these very files, take the actual `VersionOwners.Runtime.route` layout `l` and the demand `d = ⟨(65424,8), l.pool, fun _ => "libnew.so".toUTF8⟩`. Read `NeededPool.readName src d.pool d.slot`. On 0 it returns the empty string; on `0xffffffff` it returns `none`. Calling `Family.options src l [d] id ⟨0,0⟩ [] d` returns two alternatives versus zero, and the corresponding `Family.realize?` succeeds versus refuses. With the actual `Removal.original?` value `o`, `Addition.assign src [] o.root.f (fun _ => 65424) o.tables 0 [.inr "libnew.so".toUTF8]` returns index 91 in both. The public runs above acquire their own subscribers. The direct calls compare only the differing source-reading premise. To regenerate, use `fixture(work,"A")`'s second returned file, locate the first zero tag in the SHT_DYNAMIC rows, write the test value at the following eight-byte operand, and run the two commands with `--output` in the fixture directory. [Option source and result relation](../../../../theory/ElfTheory/NeededPool.lean#L141) · [Literal index search](../../../../theory/ElfTheory/Addition.lean#L123)

Changing that premise alone reaches at most the 59 lines of bounded resident matching, assignment and its source lemma in `Addition.lean` (109–167), within the selected 7,790-line maintained command. It supplies no new dynamic row, retagging, final stop, original-address retention, NOTE erasure or retirement of an unwanted package reference. Conversely, a separate resident index search per destination only covers fixed pools and independent choices. REPLACE can change an absent spelling, requires compatible bytes for physically overlapping selectors, and can move a retained spelling. The earlier resident-role theorem grants a concrete index for every role, proves joint byte consistency, and retains all original pool bytes. It is explicitly sufficient on a staged file; new strings and original-to-staged transport need further grants. The old scalar inverse uses little-endian `Word.readAt`; the general format-aware resident selector also has big-endian clients. The tested changed public resident entry already restricts inputs to ELF64LE. No whole constructor or public proof family is removed by exchanging these target expressions. A larger substitution would have to unify the original/staged pool storage offers, typed physical word assignments, and the final original-consumer frame while deriving the real operations' source implications. [Historical resident theorem and restrictions](ResidentRoles.lean#L16) · [Physical shared-word inverse](../../../../theory/ElfTheory/NeededPool.lean#L177) · [Selected format gate](../../../../theory/ElfTheory/Removal.lean#L29) · [Format comparison](../../ordered-row-template/Formats.lean) · [Nix registration and retirement](../../../../theory/tests/nix_rpath_refs.py)

A 21-byte case keeps both old names valid. The eight-byte operand at 0 and four-byte operand at 8 each hold 1. The pool at 7 has the one-byte name `0x01` at indices 1 and 5. The pool at 16 has `a` at 1 and `b` at 3. The resident search chooses 1. With an empty writable string window, the joint solver returns the exact input for `a`. Requesting `b` changes byte 8 to 3, destroying the first spelling there, and byte 0 to 5, preserving its meaning. These are the only two changes. The 32-line kernel check supplies both layouts directly. ELF election and package behavior are outside its scope. The complete selected editor and proofs remain 8,114 lines and 432,854 bytes at `393c467df`. [Overlapping operands](OverlappingOperand.lean) · [Joint choice](../../../../theory/ElfTheory/NeededPool.lean#L15) · [Selected cost](../../../../theory/tests/upstream-suite.json#L4007)

## When do the loader and the section consumers accept a rebound string table?

On a GNU-linked, versioned AArch64 DSO, the public command at `39c32eaf3` replaces `libold.so` with `box` by moving its 35-byte pool from file offset 608 to 932. The file stays 67,728 bytes. Both the NEEDED operand and GNU version owner change from index 15 to 35, the call changes from 31 to 79, the suffix export still returns 46, and a live read at the original pool VA still returns all 35 bytes. Staging the copied prefix plus `box\0` there first and then running the resident versioned solver gives the same complete file. `Addition.stage?` already uses the same `TableReplacement.Input.prepare?` for names. [Public fixture and reads](pool-binding.py) · [Shared storage acquisition](../../../../theory/ElfTheory/Addition.lean#L23) · [Role and storage capacity](../../../../theory/ElfTheory/TableReplacement.lean#L70)

On that same source, first RUNPATH of length 3,128 ends exactly at 4,096 and works. One more byte sends the new pool to 196,608. The selected command prints the requested path, yet glibc 2.39 refuses the DSO. Both LOAD rows satisfy page congruence. For a 4,335-byte request the first page-rounded mapping ends at 0x32000, after the last mapping starts at 0x1f000. Glibc rejects that order while reserving the DSO’s image. Pinned upstream produces a 137,089-byte file that runs, then both editors can replace its versioned dependency. A 67,728-byte representative with the long pool at 932 also runs. Upstream can replace its versioned dependency, while the selected editor declines that continuation. [Public boundary replay](pool-binding.py) · [Original and prospective mappings](../../../../theory/ElfTheory/ExtendedLoad.lean#L11) · [glibc load commands](https://github.com/bminor/glibc/blob/glibc-2.39/elf/dl-load.c#L1124-L1158) · [glibc DSO mapping](https://github.com/bminor/glibc/blob/glibc-2.39/elf/dl-map-segments.h#L95-L122)

Three independent pool bindings rule out unconditional unification to a single pool. In the paired files, one NEEDED index reads `red` through the named section, `blue` through the DYNAMIC section link and `libold.so` through the runtime mapping. The second file reads `red`, `blue`, `box` at index 35. Its GNU `vn_file` follows the mapped and version-section-linked table to `box`, and its call returns 79. Both preserve the original fixed-address pool. A single bounded lookup at one index yields only one value. The selected editor refuses this source. Upstream publishes a forward edit of the first file and a reverse edit of the second that the loader cannot use. These witnesses establish the three reader observations and the limits of both editors on these inputs. [Independent roots and continuation replay](pool-binding.py)

For the successful long first SET on the 8,480-byte private zlib executable, rebinding alone followed by the resident setter loses an existing success. The staged file decodes index 244 to the requested 4,329-byte path. The resident setter registers the enlarged RX file range [0,13054), which covers the destination operand at 3040. AMD64 similarly blocks index 61 at 2120, and the O32 originals fall outside the resident setter’s ELF64LE domain. The whole selected measurement remains 7,067 reachable and 7,790 maintained lines. This construction retires zero. A shared operation would need to carry *each original reader*, its phase and the fresh loader’s image reservation through both the table binding and the row change. [Running private package and continuation](../../../../theory/tests/first_runpath.py) · [Original enrollment](../../../../theory/ElfTheory/Addition.lean#L208) · [Earlier sectionless, unversioned shared constructor](../../../49-shared-growing-name-construction.md)

Replay the versioned DSO on AArch64 with GNU binutils and glibc 2.39 using `python3 -B research/denotation/tests/growth/pool-binding.py --tool /path/to/39c32eaf3/patchelf-theory`. The script builds upstream at `2b4b49d36`, or accepts its executable with `--upstream`.

On the 67,728-byte DSO, the following two alternatives leave the terminal nonallocated sections at their old locations. Each copies the active pool prefix, appends the 4,335-byte RUNPATH with its NUL, transports the static section symbol, and extends the first readable LOAD through the new table. The unchanged public setter then installs the resident path on that intermediate. Starting at 932 instead of 4,096 changes byte 968 from 0 to 79. Both files run the versioned call (31), its exported alias (46), and retain all 35 old pool bytes at the original VA. Declaring a one-byte absolute object at 968 makes the difference observable through an enrolled original reader. The 4,096 placement retains zero through the subsequent upstream dependency replacement, whose versioned call returns 79. On the 932 placement that subsequent upstream command fills the observed byte with 90. The replacement in the tested historical command declines both files. Run `python3 -B research/denotation/tests/growth/pool-gap.py SELECTED PINNED_UPSTREAM` to replay source and final reads. The two files witness the requested edit in glibc’s 4 KiB DSO world. The intermediate rebind still needs its own original-source qualification before it can supply an ordinary command. [Generation and live reads](pool-gap.py) · [Exact mapping required by the current row plan](../../../../theory/ElfTheory/Addition.lean#L184-L203)


The ordinary candidate built as `8211a8f28123` uses the existing original DYNAMIC-row assignment and its publication proof for both EOF and interior storage. After each earlier licensed EOF offer misses, it uses `firstFree` on the original directories, section and segment extents, and enrolled original subscribers. Its in-file resource places the pool at 932 on the original and 969 when the original declares the object at 968. On each original, `GapSource.lean` uses the elected position, the original LOAD offer, the original write permissions, the staged directory and NOTE capacity, and absence of an earlier resident edit to construct a proof that the ordinary setter publishes a file with its enrolled readings. The public commands independently choose those same offsets, remain 67,728 bytes, and return 31/46. Their subsequent upstream replacement returns 79/46 and reads 90/0 at 968 respectively. The `a874af743` replacement declines both. The subsequent selected command can complete the two operations on new representatives. [Actual versioned continuation](pool-gap-next.py) This branch also copies the original terminal section immediately after the rebound pool as required by its existing plan. [Source qualification](GapSource.lean) · [Independent consumer and public continuation](pool-gap.py)

The quantitative glibc eligibility correction by itself costs 7,825 maintained lines. At the same guarantee, supplying an in-file interval and generalizing the existing publication proof costs 46 further lines and 2,011 bytes, for 7,871 maintained lines. The executable import closure is 7,147 lines. To replay on the host above, put the pinned Lean SDK on `PATH` and run `python3 -B research/denotation/tests/growth/pool-gap.py LEGACY_SELECTED PINNED_UPSTREAM --theory /path/to/built/candidate/theory`. Writing one otherwise unclaimed nonzero byte at the original proposed start, 932, makes this constructor decline the long SET. The 4,096 alternative still retains that byte and runs 31/46. Thus the source theorem gives a sufficient resource for the two qualified originals, and the zero test at the first offered position bounds this search. The previous all-input compatibility of an earlier fixed assignment against its historical first-path command has its original frozen domain. [Cost method](../../../measure-theory.py) · [Resource and occupied-site replay](pool-gap.py)

## Which original reading blocks ADD on the upstream property test?

At seed 2085591, case 3 builds an AArch64 C++ PIE with BFD and `-z norelro`. It throws and catches the integer returned by `dep_value@LIBDEP_1.0`. Removing the absent `libextra.so.0` succeeds. Selected `02280b24` prints the four original NEEDED names and refuses the subsequent ADD. Broader `f484a71c` prints those names and prepends the requested dependency. The original has 30 active DYNAMIC rows, a stop and four more row slots. Its first three NEEDED string views, the enrolled object reader and the startup permission check without relocation subscriptions all succeed. `RelocationTargets.reading` is the first veto: it rejects two main-table `R_AARCH64_ABS64` records for undefined `_ZTIi` and `__gxx_personality_v0`, each with zero addend. Changing just one opcode to GLOB_DAT still gives the refusal. Changing both admits the existing selected ADD. All four source programs print 42. [Pinned test and its loader setup](https://github.com/NixOS/patchelf/blob/2b4b49d36b62690860414dd127f567be4f1f3208/tests/property-rewrite.sh#L65-L109) · [Running control](needed-abs64.py) · [Original ADD conditions](../../../../theory/ElfTheory/Addition.lean#L208-L240)

Ordinary GNU AArch64 LP64 relocation looks up both types in the same class and writes the resolved symbol address plus the explicit addend. JUMP_SLOT has different lookup and lazy-binding rules. glibc also excludes ABS64 from its loader-bootstrap switch. This trial concerns the externally resolved main-table records of a normally loaded program; it assigns no bootstrap meaning to ABS64 in a loader editing itself. The narrow interpretation admits ABS64 for a nonzero ordinal, an undefined original symbol and addend zero. It retains the original symbol records, relocation table and destination spans with their existing file/memory rules. Only the *interpretation* recognizes the shared assignment; each published `r_info` word still encodes ABS64. The host's glibc interpreter has no ABS64 records. [Loader class and assignment](https://github.com/bminor/glibc/blob/glibc-2.39/sysdeps/aarch64/dl-machine.h#L102-L108) · [Lookup, IFUNC and bootstrap switch](https://github.com/bminor/glibc/blob/glibc-2.39/sysdeps/aarch64/dl-machine.h#L166-L190) · [One-module change relative to selected](needed-abs64.patch)

The ordinary command now selects the existing relocated-pool binding in `Addition.prepare?`; its in-place binding still fails. The existing `Addition.from_source` theorem instantiates on the untouched property input using the actual staged binding and row-permission witness. It gives all three ordered NEEDED lists, unchanged total length and retained enrolled bytes. Its source condition already contains the successfully constructed binding. It does not give a layout-free capacity theorem. Both resulting files place the extra name before the old four, preserve the complete 36- and 32-byte named GNU notes and their 68-byte nominal/mapped carrier, and keep the same dynamic symbols, version report and two ABS64 records. Both run with the extra provider and fail with exit 127 when only it is withdrawn. The original still prints 42 without it. On either ADD output, *both* editors can remove the new dependency and the guest again prints 42. [Existing witness](../../../../theory/tests/AdditionSource.lean#L6-L27) · [File law](../../../../theory/ElfTheory/Addition.lean#L340-L363) · [File comparisons, withdrawal and continuation](needed-abs64.py)

The two representations make opposing promises to an enrolled original byte. The selected assignment reuses old NEEDED rows for the first four names and puts the fifth at the old stop. Broader shifts the entire active prefix down one row to prepend the request. Before and after each publication, a preloaded DSO reads both original virtual addresses from the main image's actual load bias. The official guest still prints exactly 42 under both binding modes (the linked main itself has BIND_NOW). [Live reader](needed-row-reader.c) · [Broader prefix and retained operand law](../../../../editor/Editor/Dynamic.lean#L1675-L1735)

| Actual or proposed source and output | RUNPATH tag byte at 0x11050 | Byte at 0x111f9 in the original stop operand |
|---|---:|---:|
| Original | 29 | 0 |
| Narrow selected ADD | 29 | 1 |
| Broader ADD | 1 | 0 |

Declaring a one-byte `STT_OBJECT` in the original .dynamic at 0x11050 admits only the selected assignment. Declaring the byte at 0x111f9 admits only the broader assignment. Both admit the adjacent tag byte and an independently registered original ABS64 `r_info` byte. The refused calls preserve the output sentinel. The observable equation is `newNames ++ oldNames` for each enrolled NEEDED stream, with separate original subscribers. Imposing either concrete row order on every client loses a feasible edit. The first-path publisher and the broader prefix writer remain reachable. [Public entry and selection](../../../../theory/ElfTheory/Addition.lean#L570-L581) · [First-path alternatives](../../../../theory/ElfTheory/FirstPath.lean#L372-L379)

A wider trial also treated ABS64 like GLOB_DAT in `PoolUses.demanded`, which decides whether a pool operation acquires the *whole* relocation table. A real original distinguishes it. The last counted RELATIVE store originally places `B+0x11300` into its own cell. Reduce the relative count from four to three and encode that store as the defined local .data section symbol at `B+0x112f8` plus eight. The source still executes and computes the same pointer at every load bias. A dependency rename to `librep.so.0` runs under the original selected editor and the narrow trial. The wider trial triggers whole-table inspection and refuses on the nonzero addend, leaving its destination untouched. Its native SHA-256 starts `4b08ac5c`. It used `kind == glob || (glob == 1025 && kind == 257)` in the main-table type check, the symbol-enrollment check, and the existing defined-symbol gate. The narrow result retains this previous rename. [Original trigger](../../../../theory/ElfTheory/PoolUses.lean#L114-L117) · [Its caller](../../../../theory/ElfTheory/PoolUses.lean#L245-L256) · [Exact equivalent store and public comparison](needed-abs64.py)

The narrow source SHA-256 is `a089515297fdb097a5ca351aa9e2289c9c7095d08239889d455e5deccd8c21d8` and the matched privately relinked command is `7f72072a27b06155e6140e6552708a28a9bbefc73ae1f74a8b282fb42492c9ae`. The imported module grows from 120 lines/6,161 bytes to 122/6,277. At this revision the selected maintained command grows from 8,229/440,119 to 8,231/440,235 and retires zero existing proof or writer lines. Broader remains 7,954/448,272. Original `d9c15ebc` gave selected output `092732b8` and broader output `e0cd7118` at the same length of 10,472 bytes. The script regenerates the upstream package in its private directory; the embedded original RUNPATH and build ID vary with that directory. [Research patch](needed-abs64.patch) · [Original archive and generated case](needed-abs64.py)

On an AArch64 GNU/Linux host with GNU GCC, BFD and gold, supply the original selected binary, the patched selected binary and the broader binary. For the source-witness check, set `LEAN_PATH` to the patched theory and its editor facets and add `--lean /path/to/lean`. The optional `--shared` takes the rejected wider comparator.

```sh
python3 -B research/denotation/tests/growth/needed-abs64.py \
    /path/to/original-selected /path/to/patched-selected /path/to/broader
```

### Which consumer owns gold’s compiled DYNAMIC root on the long ADD?

At selected `b978cf597` the first remaining property failure, seeded case 11, is an existing RUNPATH in a runnable C++ PIE linked by GNU gold with 16 KiB maximum pages. Its local hidden object symbol #40 is named exactly `_DYNAMIC`, belongs to SHT_DYNAMIC #21, and spans the full PT_DYNAMIC at VA 0x7d10, length 576. On the reproduced file, the selected binding already finds a 697-byte table at 0xd28. Both original and rebound inputs yield the same role names, version-owner readings and all other observed objects. The only differing object in the ordinary and targeted queries covers those 576 bytes. The selected constructor requires both observations equal. Its existing first-RUNPATH alternative requires no original RUNPATH. [Actual binding](../../../../theory/ElfTheory/TableReplacement.lean#L51) · [Source probe](GoldPathRoot.lean) · [Prior scoped suite](needed-abs64-suite.json)

Through three fixed VAs in the original root, a probe in the running process read DT_STRSZ 427 → 697, rebased DT_STRTAB relative address 0x430 → 0xd28 and RUNPATH index 363 → 427 after the broader ADD. The resulting pathname was exactly the requested concatenation. Holding the old size and index leaves only 64 bytes to the bound, while this pathname and its terminator need 270. Extending or finding more physical storage cannot satisfy that original-root contract. Both packages bound `dep_value@LIBDEP_1.0` to the same private DSO and printed 42 with `LD_BIND_NOW` unset and set. The stock input already requests immediate binding. Withdrawing the provider gave exit 127, and restoration recovered 42. The seed's original absolute path includes its temporary directory, so exact pool widths and file hashes vary with the run. [Stock case and fixed-address reader](gold-path-root.py)

Changing just the symbol's leading underscore makes both commands refuse. Changing only its size to zero admits the ADD on both. Adding a separate one-byte object with the same name at DT_STRSZ byte zero or one makes the broader ADD refuse. Byte two, unchanged by the edit, lets the broader ADD succeed. Its `objectQuery` recognizes the exact linker root by its name, type, binding, visibility, section, address and size. The smaller command enrolls sized objects as raw reads. The root can be a parsed DYNAMIC subscriber while an independently declared alias still requires exact bytes; the running fixed-address probe can observe the numeric change independently of declarations. A shared source interpretation must keep these demands distinct. No constructor or proof was retired in this comparison. [Broader object interpretation](../../../../editor/Editor/Dynamic.lean#L682) · [Selected object interpretation](../../../../theory/ElfTheory/PoolUses.lean#L121)

From the repo root run `python3 -B research/denotation/tests/growth/gold-path-root.py /path/to/7f72072a-selected /path/to/f484a71c-broader`. Append the pinned SDK’s `bin/lean` with `LEAN_PATH` pointing to the built theory, editor and Batteries facets for the original/rebound comparison.

The upstream property process supplies the original provider through `LD_LIBRARY_PATH`. The pathname written by ADD therefore need never resolve a library. A second replay installs another `libdep.so.0` exporting the same `dep_value@LIBDEP_1.0` and returning 73. It appends a 205-byte `$ORIGIN` component on the same stock case. With no loader path supplied by the environment, the original directory wins and returns 42. Removing that provider makes the original exit 127 and the broader edit return 73. Moving the edited tree preserves 73. Removing the remaining provider gives 127; restoring both restores original precedence. The next SET by either editor selects `$ORIGIN/release`; only installing the provider there restores 73. The test checks the actual GNU versioned binding and runs from `/`. GNU readelf reported `DT_FLAGS = BIND_NOW` and `DT_FLAGS_1 = NOW PIE` on both the stock original and the matched compiled requester. Both runs therefore use immediate binding on this toolchain. The replay prints the tags for each fresh build. [Native package replay](gold-path-provider.py) · [Upstream oracle at the pinned commit](https://github.com/NixOS/patchelf/blob/2b4b49d36b62690860414dd127f567be4f1f3208/tests/property-rewrite.sh#L46-L58)

A matched gold C++ requester reads through the linker-resolved `_DYNAMIC` expression and also reads the low byte of `_DYNAMIC[12].d_un` at its fixed original address. In one run the root stayed at VA 0x7cd0, DT_STRSZ grew from 499 to 762, and its low byte changed from 243 to 250. Replacing the first underscore of the static symbol spelling with X changes exactly one file byte outside the declared LOAD contents. The original executable still returned 42 and reported identical dynamic values. Both editors refused ADD on this one-byte source variant. Making the identical spelling change on the already-published file preserved its new dynamic readings. The static name is evidence the broader constructor uses to recognize the parsed root. The compiled consumer uses the linked address and observes the fields regardless of that name. [Compiled root and fixed-byte read](gold-root-client.cpp) · [Name and address controls](gold-path-provider.py)

A fitting SET tests whether the new name check loses an earlier success. On the same linked client, only the static symbol’s `st_name` changes. The last byte of its linked string table denotes a valid empty name. An offset one byte later is out of bounds. GNU readelf displays an empty name and `<corrupt>` respectively. In each case the original process still calls provider 42. Selected `7f72072a` and candidate `ed2c909a` both print the old path and emit identical files for `--set-rpath '$ORIGIN/release'`. The relocated output calls the alternative provider 73 and retains the original DYNAMIC address, table size, string-table address, path index and fixed low byte. This establishes earlier-success retention for those two name boundaries. The long ADD needs permission to change three of those coordinates. Run the existing gold command with `ed2c909a` as its second editor to reproduce both operations. [Source mutations and public reads](gold-path-provider.py) · [Compiled reader](gold-root-client.cpp)

### What does the original case 11 imply about the published ADD?

With the changed root interpretation in selected `ed2c909a`, the Lean replay starts by reading the path that the command would print. It checks one RUNPATH, no RPATH, three original readings of the same nonempty string, three matching ordered NEEDED lists, and an empty strict cache view. A nonempty original gains at least the colon, so ADD's agreement and change guards follow from those readings. Given the existing row resource, `FirstPath.set_from_search` then gives a concrete successful setter, the freshly elected new path and old dependency order, and preservation of all 17 original relocation intervals. The public process separately exercises argv parsing, output and subsequent SET. [Source implication and executable witness](../../../../theory/tests/AdditionSource.lean) · [Installed setter law](../../../../theory/ElfTheory/FirstPathPublication.lean) · [Public operation](../../../../theory/ReplacementCmd.lean)

The witness computes `Addition.input?` on the original and licenses the selected row assignment against the original subscribers over the whole schedule and against the subscribers of the rebound pool for the final row write. The NOTE premise is `ResolutionNote.state (View.schedule src ws) = ResolutionNote.state src`. On the 63-byte original path, ten changed bytes occur in two of the original NOTE reader's eight distinct trace intervals. Six are the address, file offset and size of the string-table section in the 2,048-byte section directory at 19,072. Four extend the LOAD's file and memory sizes in the 504-byte program directory at 64. All opaque NOTE payloads and the elected empty cache survive. An original requirement to keep every byte fetched by this NOTE reader would exclude the working file. A proof from independent original capacity and NOTE geometry remains open. [NOTE election](../../../../editor/Editor/ResolutionView.lean) · [Row binding and nested permissions](../../../../theory/ElfTheory/Addition.lean)

To separate the singleton theorem from the command's domain, the replay puts the effective RUNPATH in the original stop slot and gives the earlier RUNPATH the spelling `libdep.so.0`. A separate one-byte object at the earlier operand permits ADD and retains byte 147. An object at the winning operand's low byte vetoes it (107 → 171 in the 63-byte run); the adjacent high byte stays 1 and permits it. Both successful edits keep the earlier name, lend the longer path to the last slot and run the original versioned call returning 42. The singleton source replay refuses the admitted earlier-slot original. To repeat both the native and kernel checks, append `--append-source /path/to/lean` to the gold command above, using `ed2c909a` for the second binary and its matching package facets in `LEAN_PATH`. The research proof and witness add 66 lines and the Python replay grows by 36 net lines. They retire no installed constructor. [Duplicate slot replay](gold-path-root.py) · [Last-slot reading](../../../../theory/ElfTheory/PathOperation.lean)
