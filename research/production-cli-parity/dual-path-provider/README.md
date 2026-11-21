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
