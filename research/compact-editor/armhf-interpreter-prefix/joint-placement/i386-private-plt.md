# Which address does a lazy i386 binding preserve?

On the tracked Linux i386 executable, the initial four-byte puts GOT cell contains VA `0x080482f6`. The first instruction there is PUSH, starting with `0x68`. Ordinary unprelinked glibc lazy relocation uses the original cell and the load bias. Reading the instructions or application data reached via its result is a subsequent operation. A forced-eager caller can bypass the initial trampoline entirely. [Pinned loader and package](README.md#what-does-the-linux-i386-lazy-resolver-read) · [Source acquisition variants](../../strict-shorter/program-extent/owner-replay.md)

Changing just the earlier weak GLOB_DAT destination at file offset `0x298` to VA `0x080492f6` gives it a writable private mapping of **file offset 0x2f6**, which also supplies the executable target at VA `0x080482f6`. The candidate at `d36c7811` rejects this edit when its relocation destinations intersect the entire PLT section in file coordinates. The 97-line alternative maintains the original lazy cell, its prior-write exclusions, symbol inputs, defined symbol extents and binding-mode restrictions. It admits first RUNPATH. On Ubuntu glibc 2.39 the original and its edited file print `Hello world` with lazy and immediate binding. A six-byte main that returns the word read at the writable VA exits **0** in both files. Reading the executable VA instead exits **104** in both. All four results repeat with immediate binding. [Independent post-startup measurements](i386-private-plt.py)

Clearing only `SHF_EXECINSTR` on the declared PLT leaves both guest calls intact before and after the pointer-based setter. Giving GLOB_DAT the actual executable VA `0x080482f6` instead makes the source and the accepted output both fault before main. The pointer comparison preserves an input of the relocation arithmetic. Equality of that arithmetic does not ensure that the application it reaches will execute successfully. A branch from retained PLT code to an application read of the edited STRSZ word distinguishes that stronger claim on a working source. [Application observation and explicit enrollment](README.md#which-reads-belong-to-the-program-reached-through-the-lazy-plt)

On this ordinary first-RUNPATH route, original bounded PROGBITS sections already enter the guard for program/section metadata writes and the guard for changed DYNAMIC rows. Writes to section-symbol values check every other file-backed section. Appended content begins at or beyond the original EOF. For pages that already have an owner, LOAD extension preserves permissions and original file origins. These checks preserve bytes in the declared sections independently of whether a lazy slot points into them. The SET entry on ELF32 reaches this reader only through its first-absent-path fallback. Other editing routes use the default ELF64 little-endian roots. Pathless SHRINK and REMOVE can return the original ELF32 file. [Constructor](../../../../theory/ElfTheory/FirstPath.lean#L102-L146) · [Section symbols](../../../../editor/Editor/SectionSymbols.lean#L51-L61) · [DYNAMIC and original sections](../../../../theory/ElfTheory/Removal.lean#L99-L122) · [Existing page mappings](../../../../theory/ElfTheory/ExtendedLoad.lean#L73-L80) · [Ordinary argv](../../../../theory/ReplacementCmd.lean#L115-L150)

| Reader | Reachable command lines / bytes | Maintained theory and shared sources | Both products and proof sources |
| --- | ---: | ---: | ---: |
| Original at `6d3b79a8a` (82 lines) | 7,003 / 370,750 | 7,726 / 411,416 | 13,532 / 754,012 |
| Section, `d36c7811` (111 lines) | 7,032 / 372,569 | 7,755 / 413,235 | 13,561 / 755,831 |
| Pointer, `9644968c` (97 lines) | 7,018 / 371,691 | 7,741 / 412,357 | 13,547 / 754,953 |

The cold pointer build completed both default Lake targets and produced native SHA-256 `0669bac1facebf7ee2c1fed06c602653ab927d79a56503e10dd3ec79c246b08e`. Its counts use that build’s two import manifests. The section comparison changes only the reader source in the same closure. The single-module difference includes 878 fewer bytes compared with the section condition. The pointer comparison has the same public declarations. The existing arbitrary-input equality of the query on supported little-endian ELF64 AMD64 and AArch64 reduces by reflexivity with this reader too. The i386 section and pointer variants have different admitted domains and file-area results. [Measurement method](../../../measure-theory.py) · [Original-query law](../../strict-shorter/program-extent/StartupCompatibility.lean)

From the built checkout with its Lean SDK on PATH, build the section comparator with the existing `startup-bindings.py prepare source` instructions. Run the following with `section` pointing to that native. The preparer verifies the source hashes on both sides of the ablation and requires an empty directory. The guest replay checks both public results, ordered dynamic and lazy relocation readings, declared PLT bytes and process exit statuses. [Baseline preparation](../../strict-shorter/program-extent/owner-replay.md)

```sh
testdir="$PWD/research/compact-editor/armhf-interpreter-prefix/joint-placement"
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
python3 -B "$testdir/i386-private-plt.py" prepare "$work"
(cd "$work/theory" && lake build patchelf-theory ElfTheory)
python3 -B "$testdir/i386-private-plt.py" check "$section" "$work/theory/.lake/build/bin/patchelf-theory"
```
