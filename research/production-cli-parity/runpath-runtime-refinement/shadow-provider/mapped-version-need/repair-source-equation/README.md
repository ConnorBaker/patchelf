# Mapped GNU provider-word repair

On production `797e1886`, the main and opened i386 loader roles can select the same GNU version-need provider word. The equation in `RepairWords.lean` unfolds the actual `MappedRequirements.repair` in the case of one requirement per role. It returns exactly the result of `MappedVersym.restore` on the candidate after the two elected four-byte word writes. The proof consumes the actual original and candidate readers, an unchanged auxiliary requirement, a changed provider spelling, an available common pool index and the writer's clearance checks. Candidate bytes are an input to this stage law. Success of restoration, the complete replacement, and native execution require separate evidence. See `797e1886:lean/Patchelf/Elf/MappedRequirements.lean`.

Both inputs have a reachable GNU version-need group. They differ by the declared group count, one or zero. Replacing `libchoice.so` with `other.so` elects index 42 at file offset 21924 for both roles in both candidates. In each of the four runs, one byte differs between the candidate and the provider-word output, and the actual repair returns the exact word output. The fitted candidate's finish returns the actual public bytes. The stored candidate's finish rejects a mismatch in mapped dependency names even though its provider-word repair succeeded. An identity request falls outside the proof driver's change premise. See `797e1886:lean/Patchelf/Elf/NeededReplacement.lean`. [Original fixture and native comparisons](../README.md)

## Replay

From the repository root, use a clean checkout of the exact production source, Python 3, and the Lean 4.29.1 SDK. Lake can fetch the pinned Cli dependency on a fresh build. The script uses one Lake graph, rechecks the selected production source hashes, compiles the three research modules into a temporary directory, checks both axiom reports and compares the actual observations, refusals and emitted bytes with the receipt. Original olean hashes are retained as provenance.

```sh
git worktree add --detach /tmp/patchelf-production-797e1886 797e1886e7a5f4d254c157b99df0e12155d9fa75
python3 research/production-cli-parity/runpath-runtime-refinement/shadow-provider/mapped-version-need/repair-source-equation/replay.py /tmp/patchelf-production-797e1886 /path/to/lean-4.29.1/bin
```

`operative.elf.gz` contains the hash-pinned 28,676-byte fixture. The replay derives the second input by zeroing the low byte of the checked `DT_VERNEEDNUM` value. The 31-line theorem module, 64-line proof-carrying driver and 22-line route probe are preserved verbatim. The publication provides research evidence and adds no production source.
