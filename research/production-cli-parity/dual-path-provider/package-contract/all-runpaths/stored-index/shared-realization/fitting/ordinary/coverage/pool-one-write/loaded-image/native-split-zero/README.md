# One exported BSS array across overlapping LOADs

The selected f2c executable rejects a fitting path edit on an AArch64 DSO whose 2 MiB exported array is entirely zero and readable. GNU ld's original file and a spare-header control both admit the same edit. Turning the spare PT_NULL into a later zero-only RW PT_LOAD that covers the far half of the array leaves every object byte unchanged, but the ordinary command now refuses and preserves its destination sentinel. Upstream master succeeds and its emitted DSO still exports all 2 MiB of zeros. [Native results and initial-object observations](matched.json)

| Original | Whole exported array in a fresh process | f2c validate | f2c ordinary FORCE | Upstream ordinary FORCE |
| --- | --- | --- | --- | --- |
| GNU-ld DSO | All zero | Pass | Success | Success |
| Same with spare PT_NULL | All zero | Pass | Success | Success |
| Overlapping zero-only LOAD | All zero | Pass | Refuses | Success |
| Overlap with a four-byte file prefix | ELF magic at midpoint, remaining bytes zero | Pass | Refuses | Success |

The GNU-ld file is 67,328 bytes. Its exported `package_zero` array starts at relative VA `0x20000` and ends at `0x220000`. It has one original writable LOAD spanning the complete array. The linker script leaves 56 bytes after the five program headers and before the first section. Increasing e_phnum to six registers those existing all-zero bytes as PT_NULL at offset 344. The zero-only variant replaces only those 56 bytes. Its new RW LOAD has offset zero, VA `0x120000`, file size zero, and a memory size of 1 MiB. Its alignment is 64 KiB, the LOADs have increasing VAs, and its end agrees with the preserved earlier writable LOAD. All section headers, symbol ownership, the original writable LOAD and the full remaining file are byte-identical between spare and zero-only cases. The System V ABI defines the memory beyond a LOAD's file bytes as zero. Behavior of these overlapping declarations is observed on the recorded Linux/glibc host. [GNU-ld input](fixture.c) · [Fixture construction and assertions](replay.py) · [ELF LOAD rules](https://gabi.xinuos.com/elf/07-pheader.html#segment-types)

The four-byte variant changes only the new LOAD's file size from zero to four. The file prefix contains ELF magic. Each of the four inputs and all six successful editor outputs is validated and loaded in a fresh process with immediate binding. The reader hashes the whole array and calls the shared object's exported getter at index zero, immediately before the midpoint, at the midpoint and at the last byte. Native hardware pages were 4 KiB. The zero digest begins `5647f05e`. For the four-byte prefix the digest begins `cf68e24e` and the middle getter returns 127. Both the unchanged input and upstream's edited output preserve these four nonzero bytes. The exact command requests `--force-rpath --set-rpath '$ORIGIN/lib'` from the fitting original RUNPATH `$ORIGIN/initial-private-lib`. [Source and operand bindings](matched.json) · [Four frozen input files](fixture-inputs.tar.gz)

## What the current reader and the proposed successor compute

The selected production executable's public `validate` command passes every case in the table. For the two overlapping presentations the ordinary FORCE command reports `unsupported i386 runtime extent` on this AArch64 host. In a separate Lean executable diagnostic, `pathNameSource` freshly acquires each file's actual roles. Applying `objectPayload` to the exported symbol span returns `(2097152, none)` for the GNU-ld original and spare. It returns that diagnostic for both overlapping variants in all ten acquired roles across registered page sizes from 4 to 64 KiB. The full `initialObjects` reader independently elects its own objects and fails identically on both variants. These diagnostics use research snapshot 69805713e. Its `ClassObjects` and `PathSymbolNames` sources and reached `initialObjects` definitions match f2c. The ordinary command results come from the f2c native itself. [Old reader diagnostic](Probe.lean) · [Signatures, hashes and literal results](matched.json)

On the same ten actual role layers the tested research `ZeroCells.payload` returns extent plus zero content for both original cases and for the overlapping zero-only presentation. It retains the error for the four-byte presentation. The membership test therefore distinguishes two loadable inputs that share all symbol and section bindings and differ in one program-header field. Requiring a single final zero span would exclude a useful original. Inferring zero from NOBITS ownership would accept a false equality on the file-prefix control. This successor test applies the proposed reader to the actual declared span. It does not measure a production command compiled with the successor. [Research reader diagnostic](ProbeCells.lean) · [Proposed product change](../zero-boundaries/zero-fill.patch)

The replay rebuilds GNU-ld and both variants, verifying their complete bytes against the frozen input archive. Pass `--from-archive` to start from its exact GNU-ld file on another AArch64 Linux system. The native-only tests require GNU readelf and Python 3.11 or newer. The scoped compiler comparison additionally takes `--sdk SDK_BIN --lib CHECKED_698_MODULE_PREFIX`; supply `--cells CHECKED_ZEROCELLS_PREFIX` for the tested successor. The receipt pins the SDK and reader sources. The driver removes temporary fixture directories, outputs and native extraction on exit.

```sh
python3 -B replay.py --native F2C1_NATIVE_OR_ZST --upstream UPSTREAM_2B4_NATIVE --report replay.json
```

## Direct corrected-product readings

The separate normal build of candidate `86f63c64f` exposes `ClassView.zeroFillCovers` and its amended `ClassView.objectPayload`. The probe on this build directly reads those product definitions and the complete `MappedPathSet.initialObjects`. All ten acquired roles on each of the GNU-linked, spare and overlapping zero-only originals yield a covering zero interval interpretation and the all-zero 2 MiB payload. On the four-byte file-prefix variant, all ten roles report a false zero predicate and the existing extent error. The complete object election succeeds on the three positives and reports that error on the negative. These 40 reader executions use the normal product interfaces and frozen input files. The preceding selected-f2c native verdicts and historical wrapper trial remain their respective earlier results. [Direct product probe](ProductProbe.lean) · [Reader source and interface hashes, all 40 results](product-readers.json) · [Exact historical wrapper source](ZeroCells-historical.lean.gz)

With an already built checkout of the pinned native candidate, this command authenticates the four original digests, runs the product readers and verifies the results. The earlier wrapper source is compressed solely to reproduce the earlier observation.

```sh
python3 -B product-readers.py SDK_BIN BUILT_86F_CHECKOUT --report direct-replay.json
```

## The mixed object is a remaining ordinary-command parity gap

Upstream accepts the four-byte file-prefix source under the same `--force-rpath --set-rpath '$ORIGIN/lib'` request. The output has the requested RPATH, validates and loads. An independent experiment reopens the frozen source, generates the upstream output again and directly compares **all 2,097,152 bytes reported by the live exported object** across separate processes. They agree byte for byte. Both SHA-256 digests are `cf68e24e6684895f90384486c23894bf66b1605566dc2637223f484391134754`. The four bytes at the midpoint are `7f 45 4c 46`. Seven calls to the C getter, including each of those four positions, also agree. The selected f2c native refuses before replacing its sentinel and candidate 86f likewise refuses. Rejecting the all-zero characterization of this object is correct. Rejecting the entire useful path edit leaves a parity gap for the observed mixed object. [Independent whole-object comparison](mixed-retention.json) · [Exact corrected native commands](../zero-boundaries/native-86f63c64f/public.json)

A control keeps the upstream path result and every other byte of its ELF file except the low byte of the later LOAD's `p_filesz` field. Reducing that value from four to three leaves the library loadable, its new RPATH intact and its default validation successful. The getter at index 1,048,579 now reads zero. The complete comparison finds exactly that one changed object byte, originally `0x46`. Both arrays contain nonzero data, and all four older sample positions agree across them. Thus neither the fact that an array is mixed nor the older samples decide the enrolled equality. The control is a deliberate modification of the upstream output; upstream itself retained the original object. [Reproducer, path check and direct comparison](mixed-retention.py)

```sh
python3 -B mixed-retention.py --native F2C1_NATIVE_OR_ZST --upstream UPSTREAM_2B4_NATIVE --report mixed-replay.json
```
