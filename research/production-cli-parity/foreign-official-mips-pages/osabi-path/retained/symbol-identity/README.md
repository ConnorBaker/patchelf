# What the grouped MIPS object observer retains

On product `39196b7d`, the grouped setter re-elects declared `STT_OBJECT` entries from each file. For each supported page world it retains the ordered table ordinal, symbol ordinal, optional file bytes, mapped length and mapped value. A zero-filled range has a compact representation. The observer reads the section association and virtual address to find the payload. Its result omits those coordinates, the symbol spelling and its binding. This matches the earlier MIPS [object-support contract](../../../same-spelling-mode/virtual-readback/object-support/README.md). Runtime-only symbol tables and symbolic owner queries would require their own election.

Two local static objects in table 37 of the generated package occupy distinct sections. Row 50 names `__FRAME_END__` at `0x4007b5` in .rodata. Row 53 names `_DYNAMIC` at `0x420000` in .data. Both objects designate one zero byte. The actual literal Main call requests Linux OS ABI and RUNPATH `/nonexistent`. Its 71,420-byte output changes exactly bytes 7 and 556. All declarations, including names and addresses, survive in that output.

| Final buffer offered to the grouped validator | Object values | Object locations | Grouped validation |
| --- | --- | --- | --- |
| Actual Main output | equal | equal | accepts |
| Exchange the two declared sections and addresses | equal | different | accepts |
| Exchange only the two symbol names | equal | equal | accepts |
| Exchange sections and addresses, then point one object to byte 1 | different | different | refuses |

The last three rows are counterfactual candidates with the two requested Main edits applied. The replay checks the validator body against the production source and runs it using the actual production readers. GNU readelf independently confirms the owner changes. All five registered page worlds contain seven elected objects. This establishes exactly what the postcondition distinguishes. Only the first row claims an output of the ordinary command.

A source theorem for the grouped operation must identify the re-elected objects and page contexts used by its actual reads. Equality of values over a supplied fixed list alone leaves that obligation open. The historical stationary retag proof has separate `ModeObjects.locations` and mapped-payload steps. On the actual two-byte source, raw metadata identity also follows directly by checking that all symbol rows and both linked string pools lie outside the changed bytes. Neither this fixture nor the declared-object validator proves named owner preservation for arbitrary layout-changing writers.

Run `python3 replay.py /path/to/lean /path/to/39196b7d/compiled/library` with Lean 4.29.1 and GNU readelf. Replay checks the artifact and facet digests in the adjoining candidate ledger, regenerates the fixtures, invokes Main in the Lean interpreter, checks every output line and verifies the emitted byte positions and digest.
