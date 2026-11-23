# When inserting DT_DEBUG succeeds

A missing DT_DEBUG can be installed at the head of the ordinary DYNAMIC table when the original contains one spare cell after its first DT_NULL and the insertion has permission to write the registered bytes. For that original-file family, Lean proves the actual pure `Dynamic.addDebug` returns a specific file. Reopening it with the actual `prefixWords` gives `(21, 0) :: old`. The original sequence includes the first DT_NULL and its numeric operand. An original that already has an active DT_DEBUG keeps its exact bytes, including a nonzero DEBUG operand, under the separate public `debug_present` law. [Public source implication](../../../editor/Editor/DynamicPrefixProof.lean) · [Ordinary selection and identity law](../../../editor/Editor/Dynamic.lean)

The original section and program table must select the same DYNAMIC range. Its bytes split into the active records through and including the true terminator, and one spare record of any contents. The original numeric scan on the first slice succeeds and consumes precisely its length. Neither the ELF directory nor its section-name table occupies the replaced window. The ordinary source permission checks the effective writable debugger slot, registered memory and file readers, position-relative entries and extent. For every such original, the resulting bytes are its unchanged prefix, the file-order encoding of `(21,0)`, the original active bytes, and the unchanged suffix. This captures the exact file outside the changed DYNAMIC window. The theorem runs no fresh target classifier in its premises. The proof reuses the ordinary scanner, section selection, and class-aware field reader, with no second ELF decoder. It quantifies over all four class/byte-order combinations. [Checked source qualification on actual GNU bytes](Case.lean)

## Controls and limits

| Original GNU DSO | Source qualification | Public result |
|---|---|---|
| Seven active words through NULL, no spare | Declines | Refuses for capacity |
| Same active words, one spare | Admits | Exact new eight-word prefix |
| Same active words, two spares | Declines | Succeeds |
| Terminal value 0x5a5a followed by inactive `(21,0x1234)`, one spare | Admits | Installs one active DEBUG, retains terminal value 0x5a5a |
| Original active `(21,0x707)`, no spare | Changed case declines | Existing presence theorem supplies exact identity |

The source constructor and separately invoked file command returned byte-identical outputs on both admitted cases. The capacity refusal and two-spare acceptance distinguish this certificate from a complete account of the search. Reading a writable slot in an ELF image establishes less than the initialized value observed after glibc writes the debugger pointer. Dedicated process tests exercise that later behavior. [Observed source and operation results](cases.txt) · [File digests](hashes.txt) · [Source controls](controls.py) · [Effective slot process tests](../../../editor/tests/debug_permissions.py)

At the frozen product `da16ea5772f1754aa837557273ecbf7d6d8436c9`, the complete ordinary Main cone contains 2,278 physical Lean lines. The optional source theorem adds 184, bringing the combined cone to 2,462. Its own six-module cone including five product dependencies contains 1,896. The 48-line qualification and comparison driver, declaration audit and replay are evidence costs outside those cones. No runtime logic was removed by adding the theorem. The reusable scan law transports ordered numeric words with an arbitrary original accumulator and an independently bounded embedded read interval. The executable still validates the emitted prefix on its ordinary changed path. [Checked proof](../../../editor/Editor/DynamicPrefixProof.lean) · [Complete verifier](replay.py)

From the research checkout, put the pinned Lean 4.29.1 SDK and leanchecker on PATH and run:

```sh
python3 research/compact-editor/debug-source/replay.py --editor editor/.lake/build/bin/patchelf
```

The optional `--editor` argument compares actual public file outputs. The AArch64 GNU fixture uses GCC 13.3 and ld 2.42. Set `AARCH64_CC` for a cross compiler. The verifier checks the exact source and SDK, reconstructs the product imports, runs the kernel, verifies the proof's axiom dependencies and checks hashes of all five original files and both certified outputs. [Fixture](fixture.c) · [Axiom audit](Audit.lean)
