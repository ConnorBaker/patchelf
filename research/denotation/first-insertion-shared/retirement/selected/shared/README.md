# Can the source theorem and the executable use one preceding-row resource?

The loader must see the requested active words. The linked program may still read the debugger word at its original address. Extending both elected ELF directories into unused space *before* the old table can satisfy both observations. For one row, the questions are whether it fits there and whether writing it would change a subscribed byte. Those questions have different answers even on running versions of the same package. [Package readings and predictions](result.json) · [Predecessor's source contract](../README.md)

In this candidate, `prefixSpace` interprets a particular original image and a requested row. It elects the matching program, reads the physical address and placement readers, and supplies the nine possible assignments. Its `fits` field checks bounds, alignment, mapped backing, directory and section occupancy, and relocation destinations. Its `retained` field reads the scheduled assignments against the original subscribers and file-backed sections. Both fields are available even when false. Flag insertion and staged first path insertion use this same definition. `anchoredRow` emits the assignment only when both readings hold. [Implementation against the selected Git tree](shared.patch)

The numeric source constructor projects these fields and reuses the assignments. It also checks the independently elected old words, that the flag was absent, and that reading the scheduled windows yields the requested changed words. No call to the edit command occurs in these source tests. Under its original read and header premises, `Offer.writesFile` proves the actual in-place argv publishes a changed file with the requested active words, including when the earlier placement wins. `Offer.file` identifies the predicted bytes when that placement refuses. The name and whole joint argv still lack analogous original-source laws. [Numeric file laws](Source.lean) · [Reader on original and scheduled windows](../../../meaning/JointWords.lean) · [All-input inclusion of the selected name and flag editors](../Inclusion.lean)

| GNU-linked original with no spare tag | Fits | Retains subscribed bytes | Assignments |
| --- | --- | --- | --- |
| No preceding gap | No | No | 9 |
| 240-byte gap | Yes | Yes | 9 |
| Same gap, registered byte 12 before the table | Yes | Yes | 9 |
| Same gap, registered byte 16 before the table | Yes | No | 9 |
| Same gap, declared section alignment raised to 32 by GNU ld | No | Yes | 9 |

The registered byte 12 bytes before the original row remains zero. The byte 16 before it must change to 251. In the alignment control, both public editors refuse. Forcing the assignment on that original moves the section from 0x410100 to 0x4100f0 while leaving its declared alignment at 32. The resulting package still decompresses with its original debugger slot populated, and the loader sees FLAGS₁ = 2048. The section address violates the alignment. Keeping only the spelling of the requested flag or running only the client would miss this distinction. [Original and forced output with hashes](result.json) · [Independent resource probe](ReadSpace.lean) · [GNU link and process controls](replay.py)

## Can a single public request succeed when neither first edit fits?

On the same GNU original declaring 32-byte alignment, the previously built two-row command can realize first SET and first NODEFLIB together. Both standalone commands refuse. Both sequential orders therefore stop on their first command. The two quiet argv orders and a third command including `--print-rpath --print-needed` publish the identical file. The selected editor and the earlier single-row executable refuse these requests. Their printed refusal emits only the original empty path. On the successful command the print reports that empty path followed by all three original dependency names. The joint `--no-clobber-old-sections` request also refuses. [Exact argv, inputs, outputs and stdout](joint-alignment.json) · [Earlier compound selection](../../joint-prefix.patch) · [Dependency-print condition](../../needed-phase.patch)

The successful assignment reserves 32 bytes before the elected table. Its section and program coordinates move from file/VM 0x10100/0x410100 to 0x100e0/0x4100e0. Both lengths grow from 416 to 448. The section still declares and satisfies 32-byte alignment. The executable decompresses through the private versioned provider, both debugger readings still see the original slot, and only the elected root sees the new path and flag. Removing the provider or omitting libc produces exit 127 for the respective missing library. The package distinguishes realizing the combined request from chaining either sequence of ordinary file edits. These observations concern the measured package and the two specified requests. [Process and ELF readings](joint-alignment.json) · [Build, independent native digests and replay](aligned.py)

The rebuilt executable matches the direct candidate's recorded package bytes and process observations, the 16/32-byte capacity controls, and the predictions on all eight original or previously edited inputs. On 74 fixed-PATH upstream scripts its classifications were identical in order to the direct candidate's, with 63 passes, one failure (`invalid-elf`) and 10 skips. The C++ reference passed 64 with 10 skips. The inclusion theorem compares against the selected editor. The comparison against the intermediate direct candidate covers these executed cases. The resource definition now evaluates subscriber information even when a cheap geometry check would already refuse. No claim about equal latency on all inputs follows from these runs. [Package and exact predictions](result.json) · [Ordered upstream outcomes](suite.json.gz) · [Frozen direct record](../result.json)

| Maintained source | Selected release | Direct candidate | Shared resource |
| --- | ---: | ---: | ---: |
| Linked ordinary Lean lines | 4,187 | 4,230 | 4,237 |
| Release inventory, lines | 7,541 | 7,584 | 7,591 |
| Additional inclusion, source and scheduled-word proofs, lines | — | 205 | 178 |
| Combined lines | 7,541 | 7,789 | 7,769 |
| Combined bytes | 428,940 | 442,442 | 441,069 |

The 27-line reduction in the numeric proof costs seven lines of ordinary Lean. The combined saving against direct is 20 lines and 1,373 bytes at the same charged obligations. Against the selected release the cost is 228 more lines and 12,129 more bytes, with additional behavior and a source theorem. No previous writer is retired. The snapshot generated from 65 lines of frozen selected code, the 11-line prediction adapter and the new 13-line resource probe are test inputs. They are separate from the release plus theorem counts in all columns. [Cost inventory and native digest](result.json) · [Direct inventory](../README.md#size-and-reproducibility)

Run `python3 -B replay.py RESULT.json SUITE.json.gz` here. The runner builds the patch on Git source `10bfd8e4e809cff2f68263ddd231ad6f2e920dca`, kernel-checks the registered proof set and both additional proof clients, exercises the GNU/Nix package and compares all three roles' upstream verdicts. The native SHA-256 is `24dfa8e4903f334c2f194b3157a76b79573fc52847bbfe181f10d8ce7e8b2ab3`. [Runner](replay.py)

Reproduce the aligned compound comparison with `python3 -B aligned.py RESULT.json`. This separately rebuilds the historical single-row and two-row research executables and checks both against the original native digests. [Comparison source](aligned.py)
