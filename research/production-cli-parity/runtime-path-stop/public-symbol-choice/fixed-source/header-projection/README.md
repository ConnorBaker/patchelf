# Share the header observation at its two callers

The fixed-removal symbol qualifier computed exactly the same result on every source after its header proof was separated from the OS-specific program-payload proof. The old and new qualifiers are definitionally equal. The comparison instantiates the exact original spelling of the affected definitions on the same production source and new proof. [Kernel comparison](HeaderSharingLaw.lean)

Both callers need the actual `view` of the emitted file. One follows that view into symbol names and strings, the other into OS-specific program payloads. A replay of the original header trace proves the common view once. Importing the result from the payload proof previously made the whole ELF-file parsing and OS-path proof a transitive dependency of the symbol qualifier. The resulting definitions of its computed byte and name checks are unchanged. [Shared observation](StopViewRead.lean) · [Generated-C comparison](comparison.json)

| Verified project source cone | First version | Shared header |
| --- | ---: | ---: |
| Fixed symbol-name removal | 93 modules / 14,049 lines | 69 modules / 7,691 lines |
| Symbol-name removal and OS payload preservation together | 93 modules / 14,049 lines | 94 modules / 14,049 lines |
| Full linked and mapped string-role meaning plus actual preferred chooser and publication guard | 148 modules / 32,575 lines | 147 modules / 32,448 lines |

The standalone importing caller drops 6,358 lines. The combined callers retain the same physical and nonblank line totals. Both the shared view theorem and the existing payload-preservation theorem compile. The public preferred-chooser proof includes the production Flags module. Its whole cone drops 127 physical and 114 nonblank lines after recompiling its affected branches. Compared to the earlier symbol-only theorem plus the same Flags cone (32,436 lines), the stronger public result adds 12 physical lines. The production binary is unchanged. [Dependency graph and counts](bindings.json.gz) · [Matched caller totals](comparison.json) · [Full chooser source and artifact bindings](checked-chooser.json)

Run the same command as in the parent packet with this directory’s `replay.py`. It verifies the pinned production inputs, uses the shared proof sources, checks both the public and all-input comparison roots, and reruns the same 26 controls. [Reproduction](replay.py) · [Changed proof sources](changes.tar.gz) · [Inputs, decisions and expected emitted bytes](../cases.json)

For the full chooser comparison, first run the [original whole-meaning replay](../../fixed-source-meaning/README.md). Then run `python3 replay-chooser.py "$verified_chooser_directory" "$lean_sdk" "$fresh_directory"`. This checks the original and transformed sources of the relevant modules, recompiles eight affected modules, checks the actual chooser theorem with the kernel and compares three possible emitted outputs on each of 30 inputs. The first draft of this helper omitted two definitions in the stronger section qualifier when applying the source edit. The source digest check rejected this before compilation. The final helper removes only the duplicated header argument. [Comparison replay](replay-chooser.py)
