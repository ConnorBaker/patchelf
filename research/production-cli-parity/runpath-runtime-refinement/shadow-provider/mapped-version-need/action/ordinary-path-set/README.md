# Ordinary SET with dependency replacement on versioned i386

On selected product `0834265e405e6e8a8ccaab78c8fdb642c58a1a6c`, the normal command accepts the archived GNU i386 package in both modes. Both invocations set the path to its existing spelling `$ORIGIN/a` and simultaneously replace `libchoice.so` with the filename `VER_2`. The forced invocation changes the actual tag in all three roles from RUNPATH to RPATH. Each output is 28,676 bytes. [Package inputs](../../independent/README.md)

| Reopened observation | Original | Default SET and replacement | Forced SET and replacement |
|---|---|---|---|
| Ordered linked and two runtime name roles | NEEDED libchoice.so, RUNPATH $ORIGIN/a | NEEDED VER_2, RUNPATH $ORIGIN/a | NEEDED VER_2, RPATH $ORIGIN/a |
| Startup provider in each runtime role | libchoice.so | VER_2 | VER_2 |
| Ordered required versions | VER_1, VER_2 | VER_1, VER_2 | VER_1, VER_2 |
| Selected PLT import in each runtime role | ordinal 1, choice@VER_1 | ordinal 1, choice@VER_1 | ordinal 1, choice@VER_1 |

The unchanged startup fields include revision, both requirement hashes, flags and hidden bits. The import comparison retains the relocation role, kind, ordinal, symbol and selected version fields. It substitutes only the provider in the binding. The new filename spells the second version name, but the selected import still requests the first. Requiring literal equality of original and final `i386Imports` packets would refuse both good outputs. The nine-tag role action with the real replacement list and the provider-substituted import comparison both succeed. [Actual readers](Compare.lean) · [Full ordered observations](values.log)

The original executable returns 35 with the original provider. Under either edited executable the replacement filename backed by the alternative provider gives 88, the original provider at that replacement filename gives 35, and removing just the replacement file gives loader exit 127. The original provider remains installed in all cases. The successful loader traces bind `choice [VER_1]` through the corresponding filename. [Nine guest runs](guest.json)

The mixed command performs SET and passes its result into the foreign dependency-edit phase in `CLI/Flags.lean` (`foreignPathFlags`, `publishPathOrNeeded`). Publication checks path/NEEDED string roles from the original. The mixed route falls outside `ordinaryI386Set`, which requires an empty replacement list. The existing `MappedRequirements.source_action` and `check_action` theorems describe the dependency phase's acquired source and its final comparison. Rebinding the historical 120-line proof required one additional simplifier unfold, `rolesMeaning`. Its strict compile, axiom report and kernel check pass on the selected product. The two complete command examples refute literal import-packet retention as a mixed-operation law. A general original-file success theorem for the compound command remains open. [Existing action proof](../object-projection/FactorAction.lean)

Run `python3 replay.py --repo <research-checkout> --sdk <Lean-4.29.1> --tier <joined-083-tier> --qemu <qemu-i386-static> --loader <ld-linux.so.2>`. The replay verifies the 142 reachable project-module bindings against the joined receipt, invokes ordinary Main twice in a fresh directory, compares both whole-file hashes and reopens the outputs. It uses archived package bytes and the prebuilt guest kit. The production delta is zero lines. The executable reader comparison is 41 lines including reporting. [Replay](replay.py)
