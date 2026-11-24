# Which DYNAMIC does the command read?

A single mandatory file election fails in both directions. On a working GNU executable, clearing only the name of the DYNAMIC section leaves the selected Lean command able to change an existing RUNPATH. It prints the original `$ORIGIN/old` and the edited package returns 37 after moving its sole provider to `$ORIGIN/new`. Upstream refuses because it looks up the literal section names. Conversely, leave both names and both runtime pointers intact and clear only SHT_DYNAMIC.sh_link. The original guest still returns 37. Upstream changes the existing path, leaves sh_link zero, and the moved guest returns 37. GNU readelf and objdump both report the new path. Lean refuses because its typed reader follows sh_link. These sources deliberately vary a section declaration independently of the loader. [Normal file and guest replay](replay.py) · [Upstream RPATH selection](https://github.com/NixOS/patchelf/blob/2b4b49d36b62690860414dd127f567be4f1f3208/src/patchelf.cc#L1809-L1824)

| Source and public request | Selected c0d7877a | Uniform trial | Upstream 2b4b49d36 |
| --- | --- | --- | --- |
| Unnamed DYNAMIC, print and change existing RUNPATH | Prints old, writes, moved guest 37 | Refuses before print | Refuses before print |
| Same unnamed DYNAMIC, add a fresh NEEDED | Refuses, sentinel intact | Refuses, sentinel intact | Refuses, sentinel intact |
| Unnamed DYNAMIC with no existing path, print and set first RUNPATH | Prints an empty line, then refuses | Refuses before print | Refuses before print |
| Named DYNAMIC, broken sh_link, print and change existing RUNPATH | Refuses before print | Refuses before print | Prints old, writes, moved guest 37 |
| Same broken link, add already-present DEBUG | Exact original | Exact original | Exact original |
| PowerPC input with only SHF_EXECINSTR cleared on .text, replace an absent dependency | Exact original | Refuses linkage verification | Exact original |

The positive additional-NEEDED control becomes unable to start when only the newly required library is removed. GNU readelf's path read on the unnamed Lean success also emits a diagnostic about the missing section name. Its decoded RUNPATH and a library loaded by glibc are distinct observations. The uniform trial requires literal names in `image` and enables the existing relocation-effect reader during every symbol name enumeration. It changes two independent predicates and introduces no new parser. The PowerPC input retains its normal named .dynamic/.dynstr owners, so its identity refusal isolates the effect check. [Two source substitutions](uniform.patch) · [PowerPC source and independent footprint controls](../../../mips-linkage/footprints/README.md)

### Runtime passes and maintained code

An instrumented executable recorded the following invocations while applying each normal argv. Counted phases include optional printing and election on the intermediate or final byte array. Counts use Lean's existing functions and include the actual hash and relocation scans. The dependency identity checks declared relocation symbol indices and never asks for write destinations. A changed path uses each mode. [Instrumentation against c0d7877a](trace.patch) · [Counts and complete observed diagnostics](replay.py)

| Observed function | Print and change existing RUNPATH | Add fresh NEEDED | PowerPC dependency identity |
| --- | ---: | ---: | ---: |
| image | 5 | 4 | 2 |
| references | 2 | 2 | 2 |
| hashExtent | 3 | 4 | 2 |
| relocations, symbol bounds only | 2 | 2 | 2 |
| relocations, including effects | 1 | 2 | 0 |
| prefixSite | 0 | 2 | 0 |
| dynamicObjects | 2 | 2 | 0 |

`Main` imports 17 project sources comprising 3,498 physical Lean lines at this revision. `realize` occupies 32 declaration lines and `prependChecked` 15. The 46-line `hashExtent`, 94-line `relocations`, 49-line `operands` and 27-line `image` already have one source definition each. Memoizing their repeated evaluations can save runtime work without retiring those 216 lines. The source-phase object/relocation effect check has independent users in pool placement, interpreter changes and DYNAMIC row rewrites. The final initialized-object check costs three lines and also serves deletion. The 10-line named/mapped `prefixSite` is used independently by numeric commands. Its numeric DEBUG identity succeeds above even on a file the complete name reader refuses. [Shared name and effect readers](../../../../../editor/Editor/Dynamic.lean) · [Prior matched whole-view implementation and price](../README.md)

A narrower proof could target the *final* named-table election after `insertPrefix`. It would need to transport the selected SHT, section-name bytes and runtime pages through the actual prefix write, recover all inserted numeric words in order, and preserve the original NULL operand through the earlier pool placement. The current single-row splice and terminal theorems have independent original-directory, byte-decomposition and bounds premises. They do not discharge success of this multi-name stage on every accepted file. Even retiring that final election leaves the type-linked pool and both name-role observations in the existing-name path. This experiment establishes no whole-editor source saving at matched guarantees. [Single-row file theorem](../../../../../editor/Editor/DynamicPrefixProof.lean) · [Terminal-source theorem](../../../../../editor/Editor/TerminalRow.lean) · [Earlier recorded-span comparison](../../../../../research/prior-art-and-library-reuse.md)

For replay use GNU AArch64 ELF64, GNU cc/binutils, and the standalone Lean executables built from `c0d7877a5661f187bcb211586a6c22effce4566b` with Lean 4.36.0-rc2. The optional uniform and trace patches each apply independently with `patch -p1 --fuzz=0` at the checkout root. Run `python3 replay.py --editor ORIGINAL --cpp UPSTREAM --uniform UNIFORM --traced TRACED`. Native SHA-256 prefixes are `2c050f6c34bc`, `777baa9bb059`, `ed21656ac54f` and `1dbc869f2251` respectively. The study concerns these readers, input declarations and observed command interactions. It leaves other compatible interpretations open.
