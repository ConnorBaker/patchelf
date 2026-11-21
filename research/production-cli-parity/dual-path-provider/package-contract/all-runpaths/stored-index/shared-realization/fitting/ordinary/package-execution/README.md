# Which providers move with Nix Bash?

On the installed AArch64 Bash 5.3.20, a forced RPATH of `$ORIGIN/../lib` resolves its first two NEEDED occurrences to the package's own copies of `libdl.so.2` and `libc.so.6`, even with competing copies on `LD_LIBRARY_PATH`. Keeping the same spelling and using RUNPATH makes the competing copies win. Both behaviors survive moving the same package to a deeper directory. The third occurrence, `ld-linux-aarch64.so.1`, resolves to the interpreter already mapped from its absolute Nix store path. Every directory supplies a distinct regular copy of all three libraries during the main comparison. [Normal CLI outputs, ordered names and 24 live process readings](receipt.json)

| Original or edited image | Competing directory | Available beside package | Selected libdl | Selected libc |
| --- | --- | --- | --- | --- |
| Original absolute RUNPATH | Absent | Both | Nix store | Nix store |
| Original absolute RUNPATH | On environment path | Both | Competing | Competing |
| Relative RUNPATH | Absent | Both | Package | Package |
| Relative RUNPATH | On environment path | Both | Competing | Competing |
| Relative RPATH | Absent or on environment path | Both | Package | Package |
| Relative RPATH | Only libdl preloaded by absolute filename | Both | Competing | Package |
| Relative RPATH | On environment path | Only libc and loader | Competing | Package |

Each row identifies providers by the actual file opened. The source, package and competing copies have the same SHA-256 per SONAME and three distinct device/inode pairs. Bash prints its version and evaluates `6 * 7` before waiting on a builtin. Its parent reads the live process's `/proc/PID/maps`, verifies the recorded device and inode against each pathname and checks `/proc/PID/exe`. The child then exits successfully. The kernel's `AT_BASE` belongs to the original store interpreter on every launch and `AT_SECURE` is zero. The process executes from `/` with `--noprofile --norc -c`, a fresh environment containing only the named search controls, `LC_ALL=C` and the system default PATH. The prefix is private to the test. The host filesystem and Nix store remain visible. User namespace setup on the verification host refused the uid mapping. [Replay and assertions](replay.py)

The provider promise can therefore enroll individual NEEDED ordinals and root-relative destinations. All three NEEDED strings are slash-free. With both providers present and freshly sought, the forced edit satisfies the private-destination move equation for ordinals 0 and 1. The preload and missing-private-file controls each falsify a promise that ordinal 0 is private in every environment. Ordinal 2 stays external throughout. The old pool entry for the entire NUL-terminated absolute directory disappears, while its raw bytes still occur inside PT_INTERP. These observations exercise the existing contextual interpretation's distinction between resident providers and fresh directory searches. General glibc correspondence and source-to-normal-command success remain separate proof obligations. [Existing package law](../../../../../../README.md) · [Context and prior ordinal checks](../../../../../../retag/README.md) · [Installed glibc source bindings](../../../../../../../normalize/selector/resident/source.json) · [glibc 2.44 lookup source](https://sources.debian.org/src/glibc/2.44-1/elf/dl-load.c/)

The replay invokes upstream master `2b4b49d36` and selected Lean `027bebb85` through their normal CLI. The four edited files are created independently from the same original, whose hash is checked after each command. Both FORCE results have SHA-256 `dca3b4cc230c49e5d4554878ae26955794772363e3dc6507ec4eae79af65b7fc`. Both ordinary unforced SET results have SHA-256 `08eed4a95a2592e9c1c3752cd21abd4116a45f3453c3f9781a00d93c397b5ce3`. Five Bash images (one control and four outputs) run with and without a competing environment, before and after the directory rename. The two forced outputs also run with an already-loaded provider and with a missing private provider, giving 24 direct executions. Earlier installed trials use distinct inputs such as a retained absolute fallback or a duplicate RUNPATH. [Ordinary fitting-stage proof](../README.md) · [Earlier package controls](../../../../../../mixed.json)

Run on AArch64 Linux with procfs, GNU readelf, Python 3.11 or newer, zstd for compressed inputs and the pinned Bash and glibc store paths available. Each invocation removes its own native extraction, files and directories. The optional receipt contains normalized provider filenames and executable hashes.

```sh
python3 -B replay.py --native LEAN_027B_EXECUTABLE_OR_ZST --upstream UPSTREAM_2B4_EXECUTABLE --report replay.json
```
