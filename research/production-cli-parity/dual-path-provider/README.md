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
