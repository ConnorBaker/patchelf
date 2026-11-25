# The cost of importing the elaborator into ordinary SHRINK

The joint index-and-spelling search fits in an 8,967,200-byte ordinary patchelf executable. The full CLI with separate solver modules measured 137,906,752 bytes. Its two `open private` commands brought the Batteries command elaborator into the runtime import closure. Adding that one import to the otherwise unchanged selected CLI accounts for 128,942,408 bytes on this SDK. [Ordinary candidate and source pins](../nix-shrink.md) · [Rebuild and controls](replay.py)

| Native executable on AArch64 | Bytes |
| --- | ---: |
| Selected editor at `4533b4dbc` | 8,918,568 |
| Selected entry with all three extra Lake module targets available | 8,918,568 |
| Selected entry additionally importing Batteries.Tactic.OpenPrivate, with all ordinary commands unchanged | 137,860,976 |
| Joint SHRINK, original separate-module build | 137,906,752 |
| Joint SHRINK with solver declarations in their reader’s lexical scope | 8,967,200 |
| Separate modules after GNU `strip -s` | 88,824,784 |
| Lexical version after the same strip | 5,785,856 |

The unchanged-entry Lake control reproduces the selected executable SHA256. Both ordinary SHRINK builds use the [same entry change](../nix-shrink.patch) and the same solver and proof bodies from `64889c82a`. The [source composition](compose.py) places those declarations in the same Lean file as their private ELF reader and retains the Std hash-map lemmas. The unstripped lexical native adds 48,632 bytes to the selected executable. Its 18 linked project Lean sources occupy 4,349 lines, 164 above the selected 4,185. The separate module configuration has 4,359 project Lean lines and also links the 166-line Batteries source. Both use the same 120-line C++ ABI adapter. These totals measure one implementation and its linked sources. Verification of the frozen release’s command-proof registry is a separate obligation. [Both-source inventory](../nix-shrink.json) · [Measured binaries and files](receipt.json)

Lean 4.36.0-rc2 requires `module` for both `meta import` and `import all`. A file opting into `module` cannot import this legacy `Editor.Dynamic`. Four small compiler probes repeat those checks on the actual reader. The existing module-system experiment had already demonstrated meta-only proof dependencies on a converted module graph. Colocation makes the required private declarations lexically available on the current graph. [Language assessment and prior ablations](../../../../13-lean-language-assessment.md) · [Pinned module rules](https://github.com/leanprover/lean4/blob/b35cb10cf2ced51a2fd1880cfdbf75c71ab7a35a/src/Lean/Environment.lean#L2488)

On the installed Nix libpng, both ordinary binaries removed the obsolete absolute directory and selected the same output bytes. The unchanged selected editor also emits those bytes on these two inputs. GDB therefore checks the actual unstripped lexical executable on the ordinary two-word command. It reaches `JointSpelling.realize` on both changed files and returns constructor tag 1 (`Except.ok`) to the original caller before normal exit. The original already-shrunk package exits without hitting the breakpoint and preserves its bytes. After physically moving each prefix, the process binds both `inflate` and `zlibVersion` to the expected library. The retained store RUNPATH reaches zlib 1.3.2 and the private RUNPATH reaches zlib 1.3.1. Both decode the pixel as `112233ff`. [Actual hook and package observations](../nix-shrink.md) · [Object-header tag on the pinned SDK](https://github.com/leanprover/lean4/blob/b35cb10cf2ced51a2fd1880cfdbf75c71ab7a35a/src/include/lean/lean.h#L173-L180)

Run `python3 -B research/denotation/package-binding/joint/native-imports/replay.py` on the package host with the pinned SDK reachable through `LEAN_SDK_BIN`. The replay requires GNU strip, GDB and the Nix packages recorded by the original test. It builds its native variants in temporary archives and leaves the published editor and receipts in place.
