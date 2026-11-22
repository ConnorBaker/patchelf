# Native ordinary ADD with an exported object at the path index

Product `c4dccd77ef33ed6b79d9dfc98024917fda5959e0` repairs an unsafe successful edit on an AArch64 GNU shared library. With `--add-rpath x`, the exported function still returns 37 and the exported byte remains 100. On the same original the preceding a2d8 executable returned success and changed the byte to 108. On the two-byte variant, a2d8 changed the observed bytes from `64 01` to `6c 01`. The new executable refuses that edit and preserves the existing destination, mode and modification time.

| Ordinary command on 20 source/request pairs | Successful writes | Refusals | Writes changing the exported bytes |
|---|---:|---:|---:|
| a2d8 | 9 | 11 | 3 |
| c4dccd77e | 14 | 6 | 0 |
| Pinned upstream | 20 | 0 | 14 |

The requested component is `x`, apart from one absent-spelling control. Fresh Python processes used glibc to open each successful output, call its provider-backed function and read the actual width of the declared object, including both bytes on the two-byte controls. One split source enters at 976 and offers indices 42 and 100. The new file uses 100 and differs from the original only in the next byte of the index. A watch at that higher byte instead exposes a refusal. A neighboring unwritten byte remains zero. The [fixture generator](../replay.py) derives the ELF files from GNU build inputs. The [actual command driver](watch.py) records original and final hashes, reader outputs and literal destination checks for all three editors.

## Options and original stdout

The second comparison runs nine requests on both the uniform and split originals with all three executables. Each record includes argv, environment overrides, stderr, stdout, the whole destination hash, named/linked/mapped strings and a fresh function/object read. Diagnostic paths are normalized to `$WORK`. [Complete 54 commands](option-context.json.gz)

| Candidate on the uniform original | Actual file result | Exported byte |
|---|---|---:|
| Bare ADD or `PATCHELF_DEBUG=1` | Both write a2222b2f… | 100 |
| `--debug`, `--no-sort`, `--page-size 4096`, or either order of `--print-rpath` plus ADD | All write fad553dd… (see receipt for full hash) | 108 |
| `--force-rpath` plus ADD | Writes c58b00… | 144 |
| `--print-rpath` alone with `--output` | Copies the original | 100 |

On the split file, bare ADD and environment-enabled debugging both succeed and retain the original byte. The five file-changing flag variants retain the incumbent refusal. Both orders with printing first emit the original named `$ORIGIN` and newline, including on the refused split edit. Pinned upstream emits the same bytes for bare ADD, either debugging form and either print order on each respective source, changing the observed byte to 108. Upstream changes its file layout under `--no-sort` and its requested path tag under `--force-rpath`. Both retain the changed byte. Option-independent protection remains open.

## Package checks

The 74 official upstream tests gave 65 passes and nine skips. The 91 repository tests gave 90 passes and one skip. All verdicts, skips and pinned runner metadata matched a2d8. Seed 20261119 gave 25 passes, zero failures and six skips across 31 attempts. The complete named suite took 148.907 seconds. [Every named outcome, fixture hash and skip](suite.json.gz) · [Comparison with a2d8](summary.json)

All 42 installed Nix/Conda ADD commands and all 42 matching literal SET commands have the same statuses, diagnostics, file hashes and reread path/dependency roles as a2d8. There were 42 ADD writes, 41 SET writes and one refusal preserving the destination. Ten DSOs called through their real exported APIs also matched. In the seven Nix interpreter contexts, explicit and PT_INTERP Bash execution return 43 after successive ADDs. The live header reports both requested path components while the loader link map still shows no own search path. Eight GNU freestanding executable cases retain exit 43. The BSS fixture refuses without publishing. The startup reader of offset 152 still returns 132 after the edit, compared with 224 on the original. The neighboring reader at 154 remains zero.

Three additional working DSOs with entry zero, 672 or one all retain value 37 across physical package relocation. Withdrawing their provider then prevents loading. The separate precedence checks include a counted response-file operand, prior stdout on refusal, secondary output and forced mode. The current-directory provider and the positional/dashed SONAME checks retain the prior behavior.

## Reproduction and cost

The sole normal build used Lean 4.29.1 on AArch64 and Cli at 7802da01, with the archived source and build configuration verified before invoking Lake. The normal 298-job target took 44.752 seconds. Main has 146 modules, 34,745 physical and 31,166 nonblank lines, 342 actual direct imports, 2,836 transitive compiler bindings and 148 native objects. Against a2d8 this adds 59 physical and 56 nonblank lines. The native executable is 162,091,568 bytes, an increase of 26,792 bytes. Its SHA256 is `dfc209b75da7cf6c5ef59be61130863b12926efaa863f662d53b3a6920c972f4`. [Actual compiler and link inputs](main.json.gz) · [Verified compressed archive](archive.json)

The Git bundle requires a2d8c3548 and supplies the two descendant product commits. The established build, named, seeded and installed drivers are from the normal-native-b606a959d packet at 4ee849792. The named verdicts' source field denotes the pinned test tree 7a53c7472. The runtime source is always c4dccd77e. Native recovery uses ~/.cache/patchelf-research/verified-native/ followed by the full native SHA and patchelf.zst. The compressed and decompressed hashes were checked. The first named harness setup needed its private kit directory created, and the historical Nix driver needed its current native entry point. Both corrections occurred before their respective editor comparisons.

The full tracked Lean tree contains 164 files and 37,885 lines, versus 164 and 37,826 on a2d8 and 162 and 37,525 on shipping source 92d. Six native object hashes changed. An independent audit rehashed all 146 source records, 436 imported interface files, 2,836 compiler bindings and 148 objects. It repeated six ordinary commands, the moved/withdrawn provider experiment and the seven Nix interpreter cases.

The predecessor public theorem at [6031](../README.md) has its own source and domain. This native receipt records actual c4d executions. For the incumbent labels in stored records, selected, previous, fabc in grid.json and 841 in priority.json refer to the a2d8 executable used in this replay.
