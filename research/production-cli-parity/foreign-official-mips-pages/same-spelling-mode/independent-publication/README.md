# Publish a MIPS SET across previously differing path modes

Production candidate `b3161f4f3427251bb10bb3b412d6a84dc3464841` applies to `799efe3a1f77424fc789f32306d92614eef00b1b`. Only the MIPS role guard in the ordinary path publication continuation changes. The mode writer, debugger and relocation observers, cache handling, validation and actual file writer come from 799. The public command tests in this packet use the original native editor and the candidate's actual Lean Main. The normal candidate native build and suite have a separate owner.

## Which inputs change

The previous publication guard remains first. On its refusal an ordinary MIPS SET may publish a candidate whose original linked DYNAMIC and each registered mapped DYNAMIC each contain exactly one path, matching the **entire counted operand**. At least one mapped tag must differ from the linked tag. For each of those independently reopened tables, the published ordered dynamic-string rows must equal its own original rows with only the path tag replaced. Mapped page sizes, occurrence order, multiplicity and each role's debugger operand are included. An embedded NUL and additional bytes in an @file operand fail the full-spelling test even with the same first-NUL visible prefix. When the extension declines, the guard returns the previous error.

These conditions describe the additional publication profile. A single shared initial mode is unnecessary. Recognition of the Linux MIPS32 source and one path per registered table are implementation profile restrictions. The requested effects are mode and spelling, and the checked retained observations are ordered nonpath strings and debugger operands. Consumers of other fields have only the protection supplied by the existing caller. The publication observer can reopen both files on the fallback. No general speedup is claimed.

[Law.lean](Law.lean) proves every previous successful role guard gives the same result and the same arbitrary IO continuation on all inputs. It also proves extension success from independent successful old/new reads, the original single-spelling disagreement profile, and the stated linked and mapped transformations. This is a publication-stage result. Useful success of the complete literal command is exhibited on concrete original files. No general proof derives those emitted reads from source alone. The original checker can still accept inputs outside this profile.

## Literal and loader discrimination

[controls.py](controls.py) recovers two inputs from verified Git blobs and makes distinct linked and PT_DYNAMIC file origins. It calls real entry points on separate input and pre-existing output files in both modes. Forty invocations cover 20 cases on each editor, eight newly successful source/request pairs. All previous successes retain identical file bytes. Every refusal retains the sentinel bytes and mode 0640. Cases include an unchanged matching pair, independently differing spellings, an embedded-NUL counted file, a retained read of the changing tag byte, and a mapped resolution cache. The genuine relocation-bearing provider has 32 relocation records in both roles at all five registered page sizes. Its changed result passed the existing actual relocation comparison. [Full results](literal-full.json) · [Provider check](Retained.lean) · [Relocation counts](reloc.log)

| Old role needing change | Main changed byte | Provider changed byte | Candidate public result in either direction |
| --- | ---: | ---: | --- |
| Mapped role | 556 | 708 | Single-byte tag replacement |
| Linked role | 71448 | 70728 | Single-byte tag replacement |

The package main requests `$ORIGIN/libs` and depends on libfoo, which in turn needs libbar. Under the MIPS glibc guest with no LD_LIBRARY_PATH, changing the mapped RUNPATH to forced RPATH gives exit 127 → 46. The opposite edit gives 46 → 127 because the main's RUNPATH does not supply libbar's transitive search. Both results come from the actual newly published file. Equality of spelling alone misses this effect.

The old pure `setClassPath` already constructs the useful one-byte mapped update. With a watched tag or competing mapped spelling the specialized writer declines, yet the historical fitting branch can return an identity because the linked path already matches. Its `cachePublication` can accept that identity. The normal 799 publication guard catches the differing roles and refuses. `StoredRunpath.samePath` is false on all ten traced files. [Actual branch trace](package.trace) · [Probe](Trace.lean)

## Cost and replay

The complete Main closure grows from 107 modules, 31,527 physical / 28,258 nonblank lines and 275 project import edges to 107 / 31,552 / 28,281 / 275. Flags adds 25 net physical lines. Its IR grows from 1,162,240 to 1,196,288 bytes. Main's IR remains 77,264 bytes. Only Flags and Main are source-reverse rebuilt. The separately kernel-checked 44-line Law imports Flags and has a 107-module, 31,527-physical-line total including itself. Main and Law together have 108 modules and 31,596 physical lines. The probes, Python drivers and receipts are excluded from product totals. This is a measured domain extension.

For public controls run `python3 controls.py --repo /path/to/repository --old /path/to/799 --new /path/to/candidate --qemu /path/to/qemu-mipsel-static --sysroot /path/to/mipsel-sysroot --report /tmp/results.json`. The two guest arguments are optional. The embedded fixture provenance and raw spellings are fixed in the script. The deterministic program comparison and guest status assertions also apply to a native candidate.

For proof replay, supply the established 799 source-bound product module directory as `--base`, its pinned lean4-cli source root as `--cli`, the 4.29.1 SDK bin directory as `--sdk`, the Git repository as `--repo`, and an output file as `--report` to [verify.py](verify.py). Project sources are read by Git object identity. Two actual Lake compiler setups are preserved with relative facet names. Replay verifies all 107 predecessor module and IR hashes, rechecks direct project imports, recompiles Flags/Main, elaborates Law with warnings as errors, and kernel-checks it. Compare the decompressed result with [verified.json.gz](verified.json.gz). Integration into other source revisions or later independent publication effects requires checking their own bindings and caller.
