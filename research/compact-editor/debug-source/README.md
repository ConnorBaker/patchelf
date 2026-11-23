# When inserting DT_DEBUG succeeds

A missing DT_DEBUG can be installed at the head of the ordinary DYNAMIC table when the original contains at least one complete spare cell after its first DT_NULL and the insertion has permission to write the registered bytes. For that original-file family, Lean proves the actual pure `Dynamic.addDebug` returns a specific file. Reopening it with the actual `prefixWords` gives `(21, 0) :: old`. The original sequence includes the first DT_NULL and its numeric operand. An original that already has an active DT_DEBUG keeps its exact bytes, including a nonzero DEBUG operand, under the separate public `debug_present` law. [Public source implication](../../../editor/Editor/DynamicPrefixProof.lean) · [Ordinary selection and identity law](../../../editor/Editor/Dynamic.lean)

The original section and program table must select the same DYNAMIC range. Its bytes split into the active records through and including the true terminator, one spare record of any contents, and any number of further complete records of any contents. The original numeric scan on the first slice succeeds and consumes precisely its length. Neither the ELF directory nor its section-name table occupies the replaced window. The ordinary source permission checks the effective writable debugger slot, registered memory and file readers, position-relative entries and extent. For every such original, the resulting bytes are its unchanged prefix, the file-order encoding of `(21,0)`, the original active bytes, the unchanged additional inactive records, and the unchanged file suffix. This captures the exact file outside the changed DYNAMIC window. The theorem runs no fresh target classifier in its premises. The proof reuses the ordinary scanner, section selection, and class-aware field reader, with no second ELF decoder. It quantifies over all four class/byte-order combinations. [Checked source qualification on actual GNU bytes](Case.lean)

## Controls and limits

| Original GNU DSO | Source qualification | Public result |
|---|---|---|
| Seven active words through NULL, no spare | Declines | Refuses for capacity |
| Same active words, one spare | Admits | Exact new eight-word prefix |
| Same active words, two spares | Admits | Succeeds with the second spare intact |
| Terminal value 0x5a5a followed by inactive `(21,0x1234)`, one spare | Admits | Installs one active DEBUG, retains terminal value 0x5a5a |
| Inactive `(21,0xdec0de)` in the second spare | Admits | Leaves the complete dormant record at the same offset |
| Same seven words and one spare, effective LOAD made read-only | Declines at the original debugger write permission | Refuses and preserves the destination sentinel |
| Original active `(21,0x707)`, no spare | Changed case declines | Existing presence theorem supplies exact identity |

The source constructor and separately invoked file command returned byte-identical outputs on all four admitted cases. Source qualification also distinguishes the genuine capacity and permission refusals from the separate identity branch. Reading a writable slot in an ELF image establishes less than the initialized value observed after glibc writes the debugger pointer. Dedicated process tests exercise that later behavior. [Observed source and operation results](cases.txt) · [File digests](hashes.txt) · [Source controls](controls.py) · [Effective slot process tests](../../../editor/tests/debug_permissions.py)

The first source proof at `9b1cbabe8` took 184 physical Lean lines on product `da16ea577` and required exactly one spare. Rewriting its public proof to use the checked success witness consumed 183 lines at that original scope. The generalized calculation admits any additional whole records for three more lines. The resulting 186-line proof uses the public setter’s actual typed result and replays the stopped scan under an unchanged suffix. The source-side theorem proves acceptance of the actual runtime check. Product `7855b13f3ddab8ba5c7b3f57f70858f3743c79f7`, with the typed result and registered protected-memory changes, contains 2,283 ordinary lines. Its joint Main and proof cone is 2,469 lines and the proof alone with five product dependencies is 1,903. The original qualification and comparison driver, axiom audit and replay are separate evidence costs. No runtime code was removed by adding the source theorem. [Public theorem](../../../editor/Editor/DynamicPrefixProof.lean) · [Checked acquisition and fresh reads](Case.lean) · [Complete verifier](replay.py)

From the research checkout, put the pinned Lean 4.29.1 SDK and leanchecker on PATH and run:

```sh
python3 research/compact-editor/debug-source/replay.py --editor editor/.lake/build/bin/patchelf
```

The optional `--editor` argument compares actual public file outputs and preexisting output sentinels. Use `--product HEAD` for the current Git revision or `--product WORKTREE` to rebuild the source files exactly as checked out. The verifier prints the bound revision and Dynamic source digest. The AArch64 GNU fixture uses GCC 13.3 and ld 2.42. Set `AARCH64_CC` for a cross compiler. The verifier checks the exact source and SDK, reconstructs the product imports, runs the kernel, verifies the proof's axiom dependencies and checks hashes of all seven original files and all four certified changed outputs. [Fixture](fixture.c) · [Axiom audit](Audit.lean)

Revision `180ed9b8b` keeps that public source statement and all seven controls. Its ordinal scanner and proof total 19 fewer lines. All-input reader equivalence, complete source costs and real command timings are reproducible in the [scanner comparison](scan-comparison/README.md).
