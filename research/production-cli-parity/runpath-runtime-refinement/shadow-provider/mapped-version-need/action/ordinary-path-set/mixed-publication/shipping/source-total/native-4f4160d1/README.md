# Native i386 path and provider changes on 4f4160d1

The normal `4f4160d102aedd37d83cdfce8a12b9947b376e76` executable changes both the path to `$ORIGIN/a` and the dependency from `libchoice.so` to `VER_2` on four source variants that the selected 31d92 editor refused. For all four, both flag orders produce identical files; the files match the prior interpreted output digests. The source with the last independent symbol overlapping the added write still refuses, preserving the original destination's bytes, permissions and timestamp. [Normal indexed readback and comparison with both editors](mixed.json.gz) · [Interpreted source and output hashes](interpreted.json)

| Source | Linked RUNPATH index | Mapped RUNPATH index | Package execution |
|---|---:|---:|---|
| Original unchanged spelling (`one`) | 21 | 21 | Same output as 31d92; new provider returns 88 |
| Changed spelling (`both-b`) | 21 | 31 | New provider returns 88 |
| Additional static name at 31 (`busy`) | 21 | 41 | New provider returns 88 |
| Additional static names at 31 and 8 (`allbusy`) | 21 | 41 | New provider returns 88 |
| Linked dynamic symbol selects old suffix (`dynbusy`) | 1 | 31 | Source and edited files have a pre-existing missing import; status 127 |
| Additional static name at 42 (`hold4`) | — | — | Both Lean editors return the prior placement diagnostic |

On each accepted candidate output the linked and mapped NEEDED indices are 31 and 58. Both read `VER_2`. The two path reads return `$ORIGIN/a`, and the mapped version record follows the renamed provider while its auxiliary names remain unchanged. All nominal dynamic and static symbol names match the input. On the three runnable changed-spelling variants, the normal editor chooses the new provider after moving the whole install. With lazy and eager binding the original returns 35, the edited file returns 88, and withdrawing only the new provider gives 127 on the edited file while the original still returns 35. On these crossed inputs upstream C++ returns success but retains the old mapped dependency; withdrawing the old provider breaks its output. [36 moved-install observations](relocated.json.gz)

All six previously successful companion command/source pairs preserve the exact earlier output hash. Of the other nine companion pairs, two additional changed-spelling requests for the existing import name `choice` newly succeed. The forced-mode companions retain their earlier success/refusal behavior. `hold4` is a refusal of this bounded writer. The fallback is limited to ordinary mode, one provider replacement, eligible option lists and bounded source pools.

The clean Lean 4.29.1 default build completed 308 jobs. The new executable is 161,107,112 bytes, SHA-256 `c5f0be9097aefe027baf43691c54b194a8a67cbea0c477401607826d8754b662`. Against the selected 31d92 product the normal Main closure gains one module and 124 physical lines, reaching 144 modules and 33,447 lines. The shared library remains 64 modules and 22,345 lines. Their union is 157 modules and 38,265 lines. The normal bind audit covers 260 source/config inputs, 157 compiler setups, 466 distinct imported facets and 145 linked object inputs. The two changed production files add 126 lines and remove two. Documentation changes between historical source commits are excluded from these counts. [Bindings](bindings.json.gz) · [Source census](census.json)

The AArch64 host ran the original 73 configured upstream scripts plus the separate invalid-ELF script and all 81 repository scripts. Every named verdict, script hash, all 63 initial fixture hashes and historical suite comparisons matched. Upstream had 65 passes and nine skips. The local suite had 80 passes and one skip. The fixed-seed property script had 25 passes and six skips in 31 attempts (seed 20261119). Five official cases require x86-64 Linux; one requires a 32-bit input, two require a MIPS relative debugger tag, and one needs a linker layout relocating version definitions. The local version-section case also skipped because of linker layout. The recovered local suite is from fe6e and matches this candidate's entire tracked `lean/tests` and `tests` source trees. [Per-script results, signatures, skip logs and invalid diagnostics](suite.json.gz)

Replay on the matched host from a fresh private directory with the recorded toolkit and original compile paths available.

    bash replay.sh /path/to/research-repo /path/to/empty-stage /path/to/lean-4.29.1 /path/to/cli-7802da01

The recovery archive for the executable is `~/.cache/patchelf-research/verified-native/c5f0be9097aefe027baf43691c54b194a8a67cbea0c477401607826d8754b662/patchelf.zst`. Its decompressed SHA-256 was verified. The source proof and any selection decision are independent of this native comparison.
