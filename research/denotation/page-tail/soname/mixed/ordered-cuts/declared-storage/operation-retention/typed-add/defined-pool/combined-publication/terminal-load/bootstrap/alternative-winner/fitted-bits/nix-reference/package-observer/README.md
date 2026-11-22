# Which package holds the reference?

For the ordinary Nix build used here, the reference question has two inputs. Which store paths are eligible references of this derivation? Which of their 32-byte hash parts occur in the NAR serialization of the whole output? The Nix builder passes the eligible set and output path to its scanner. The NAR writer includes directory entry names and symlink targets. The ELF's 31-byte exported name and its separately observed masked byte give a different reading of the same package. [Nix builder](https://github.com/NixOS/nix/blob/24282d2bea08a0e19935f52e25795fa87ad263fa/src/libstore/build/derivation-builder-impl.cc#L216-L233) · [Candidate selection and NAR scan](https://github.com/NixOS/nix/blob/24282d2bea08a0e19935f52e25795fa87ad263fa/src/libstore/path-references.cc#L18-L57) · [NAR name and symlink encoding](https://github.com/NixOS/nix/blob/24282d2bea08a0e19935f52e25795fa87ad263fa/src/libutil/archive.cc#L93-L111)

Eight registered builds contain the exact same 66,256-byte, already edited DSO. Every relocated package calls the export and gets 42, retains the selected bit, and reads the next 31 bytes at the same address. In each row the entire serialized output is byte-identical between columns. The only change between the two derivations is the eligibility of the real libseccomp store path. The target hash is absent from all eight ELF files. [Nix derivation](package.nix) · [NARs, registered references and native readings](results.json)

| Other contents of the package | Target omitted from build inputs | Target included in build inputs |
| --- | --- | --- |
| No other file | No edge | No edge |
| Empty file named with the complete hash | No edge | Edge |
| Symlink whose target string is the hash | No edge | Edge |
| Two empty files named with the two halves | No edge | No edge |

For a whole-package cleanup request, sibling files and derivation inputs belong to the observation. Holding the package context fixed gives the ELF editor a more useful question. Can it retain the executable's selected readings and remove every relevant occurrence within its writable region, and does the fixed context permit the requested result? A package may instead require a live provider to remain reachable after garbage collection. [Actual provider and GC-root observation](../../../../../../../case61-nix/needed-provider/README.md) · [Packages and queries](replay.py)

## Overlapping hash windows

The real target hash begins with `s` (115) and ends with `3` (51). These bytes differ in bit 6 alone. Retaining the original byte under mask `0xbf` admits exactly 115 and 51. An existential condition that permits changing the original byte still leaves open whether the entire target hash disappears.

Two GNU-linked AArch64 DSOs test that implication. Each has exactly one original occurrence at file offset 482. In one original, the immediately preceding 31 bytes equal the first 31 bytes of the target hash. In the other, the first of those bytes is different. The comparators rebind RUNPATH to the stored `$ORIGIN/new`, hold both 31-byte neighbors fixed, and submit each of the two allowed byte assignments to the actual Lean path publisher. All four publish. Each reopened function returns 42. An independent glibc link-map read confirms the requested RUNPATH and the entire 63-byte memory window. Nix builds then register the byte-identical files as outputs with the target among the candidate inputs. [Construction and executed readers](overlap.py) · [Exact locations, native observations and store outputs](windows.json)

| 31 bytes immediately before the editable byte | Assign 115 | Assign 51 |
| --- | --- | --- |
| Original prefix of the key | Nix records the target, hash at 482 | Nix records the target, hash at **451** |
| First prefix byte set to Z | Nix records the target, hash at 482 | Nix drops the target |

In the first row, changing the only original occurrence creates another match 31 bytes earlier. This exclusion applies at *any* file offset where the required 63 bytes occur contiguously in a published package member. If the middle byte is 115 the right window equals the key, and if it is 51 the left window equals the key. A runtime view synthesized across multiple physical origins requires a separate argument. The second row gives a positive witness with the same two admissible byte values. These are supplied realizations at the existing publisher. The chooser in ordinary SET has a separate source-success obligation. [File-local masked assignments and scope](../mask-choice/README.md) · [Ordinary selection counterexample](../../soname-slot/acquisition/cleanup/choice/README.md)

## What upstream master preserves

On both original DSOs, upstream sees two string references ending at the path's terminating NUL. One is the exported name beginning one byte into the hash. Upstream’s setter takes the shared-string branch and grows the string table. SET and FORCE both exit successfully and publish 131,905-byte files. In all four, glibc finds the requested path in the correct mode and the exported function still returns 42. At the enrolled original virtual address the 63-byte window changes. The hash moves from file offset 482 to 131,850, and Nix registers the target in every output. Removing the path takes an earlier branch, preserves the 66,256-byte size and the original live window, and retains the registered edge. [Upstream path handling](https://github.com/NixOS/patchelf/blob/2b4b49d36b62690860414dd127f567be4f1f3208/src/patchelf.cc#L1851-L1948) · [Fresh C++ build and six native and daemon checks](upstream.py) · [Complete results](upstream.json).

This distinguishes ordinary patchelf path semantics from the extra observations a package can request. On the separated-prefix original the Lean opt-in operation meets all three conditions together, including the requested path mode, the masked window and removal of the eligible dependency. Its 66,256-byte result is the same file independently registered with Nix. The shifted prefix refuses the single-byte realization family. [Actual ordinary SET and negative controls](source-schedule/README.md).

## When a retained export contains the entire dependency hash

Four Nix packages copied the same DSO, produced byte-identical complete NARs, and returned 42 through the same exported symbol. The symbol's spelling contains the entire libseccomp hash. Only one package omitted the registered edge. Its raw source had no registered references and the target was absent from the build inputs. Enrolling the target directly or copying a byte-identical source whose input closure already contained the target restored the edge. Package eligibility therefore needs the input closure even when the request only names one file. The Nix builder also includes the current build's output paths and recursive additions in the set of reference candidates. [Four actual package builds and complete NAR hashes](eligible-export.json) · [Replay](eligible-export.py) · [Nix reference candidate computation](https://github.com/NixOS/nix/blob/24282d2bea08a0e19935f52e25795fa87ad263fa/src/libstore/build/derivation-builder-impl.cc#L115-L124).

The linked-section observation has its own domain. Clearing only the ELF64 section-table declaration in each original DSO made the actual Lean reader at DYNSYM section 2, row 1 return no name. glibc still loaded both files, resolved the original export, returned 42 and observed exactly the same runtime path and 63 bytes at the enrolled address. This makes a section-linked name a useful contract for a declared-table consumer. The glibc 2.39 lookup obtains DT_SYMTAB and DT_STRTAB from the loaded object's link map, then checks the candidate record and its spelling. [glibc lookup](https://github.com/bminor/glibc/blob/glibc-2.39/elf/dl-lookup.c#L369-L405) · [Four complete-file observations](sectionless.json) · [Lean and native replay](sectionless.py).

## A stored suffix in a relocated Ubuntu libz package

Starting with Ubuntu AArch64 libz 1.3, upstream master added a dependency and a RUNPATH searching `$ORIGIN/old`, the eligible libseccomp directory and `$ORIGIN/new`, in that order. The two package directories supply distinct libraries with the same SONAME. Each exports a function that identifies the selected provider. After moving the package, the original selected the old provider (23). All three successful edits below selected the new provider (42), compressed and decompressed the same input, and performed identically when loaded from their separately registered Nix output directories. Withdrawing the new provider made the edited package fail to load. In a fresh process, putting the old provider directory in `LD_LIBRARY_PATH` or preloading its library changed the answer back to 23 with the exact same edited ELF, window and RUNPATH. The promise to select the new provider therefore depends on the caller’s search environment and which objects are already loaded. [Full inputs, native observations and store outputs](installed-provider.json) · [Nix build](installed-provider.nix).

| SET to `$ORIGIN/new` | File size | Retains enrolled 63-byte masked window | Registered libseccomp reference |
| --- | ---: | --- | --- |
| Ordinary research editor | 331,041 | No | Present |
| Research editor with the registered source-derived alternative | 266,041 | Yes | Absent |
| Upstream master `2b4b49d` | 266,041 | No | Absent |

Observation alone caused the ordinary editor to refuse and leave the prior destination intact. The registered alternative computes the existing suffix index. The old string started at 1494, the requested suffix starts at 1575, and both end at the same NUL. Changing the index alters two bytes. Mask 191 admits either 115 or 51 at the old hash's initial byte. Only 51 breaks the occurrence. Independently assigning those three bytes to the original reproduces the *entire* emitted file. Upstream altered 84 bytes and also removed the dependency. The public readers on this original see an OS payload, two relocation tables, two linked version demands, 20 mapped demands and 240 import readings across the enrolled contexts. This execution is outside the proposed empty-observation proof family. Equal counts alone cannot establish equality of those readings. [Original resources, complete comparison and replay](installed-provider.py) · [Actual path, import and object readers](source-schedule/SourceObservations.lean).

Replay with the authenticated schedule module directory, its matching product library, the 4.29.1 Lean executable and `/usr/lib/aarch64-linux-gnu/libz.so.1`. Both library arguments can refer to the same combined module directory. The source packet describes how to reconstruct the ordinary product. The replay verifies the imported compiler artifacts, rebuilds upstream from the pinned source, makes each package with Nix, and calls the loaders and zlib functions afresh. [Ordinary build inputs](source-schedule/README.md).

## When a package byte is also an ELF header field

The one-byte feasibility law characterizes the masked reading and whole-file hash absence. An ELF reader can impose another constraint at the same byte. The source is the separated-prefix DSO above with 51 at offset 482, so the target hash is already absent. The command still has to change the active path to `$ORIGIN/new`. At virtual address 58, the first admissible value under mask zero is zero. It clears `e_shentsize`; the real publisher refuses with “section headers have wrong size”. At 56 it clears `e_phnum`; the publisher refuses with “inaccessible i386 relocation memory” on this AArch64 file. The previous destination survives both refusals. [Original assignment and publisher probe](header-alias.py) · [Exact outcomes](header-alias.json).

For the very same mask-zero consumer, preserving the original byte in the proposal succeeds at either position. Each output equals the independently Nix-registered separated-51 ELF. Each reopened DSO returns 42, retains the entire surrounding 63-byte window, and advertises the requested RUNPATH. Constraining only the candidate search to mask 255 while keeping the mask-zero consumer establishes this directly. The full public preimage contains that file even though the first representative of the weaker byte/hash condition led to refusal. Choosing the already valid template first solves these cases. Broader changes still need the intersection with other enrolled ELF and package observations. [Six executions](header-alias.json) · [Fixed-size whole-package interpretation](nar-cell/README.md).

## Reproduction

Use AArch64 Linux, GNU binutils, glibc, a C compiler, and the Nix daemon. The recorded client was Nix 2.36.0pre20261121_24282d2. The package comparison consumes the registered clean output from the parent trial and its real libseccomp input. The window comparison regenerates both original ELFs, and uses the source-authenticated `15113183` library and a Lean 4.29.1 executable. The derivations use local build inputs and create no GC roots. The header alias replay verifies every archived product facet and recompiles its two historical solver modules and publisher from immutable Git objects. Run it with the product library itself as the second argument. [Parent reproduction and input recovery](../README.md) · [Lean prefix](../../ordinary-source/base.py)

```sh
python3 replay.py --verify results.json
python3 overlap.py "$verified_lean_lib" "$lean_4_29_1" > replayed-windows.json
cmp windows.json replayed-windows.json
```

    python3 -B header-alias.py "$lean_4_29_1" "$verified_lean_lib" > replayed-header.json
    cmp header-alias.json replayed-header.json
