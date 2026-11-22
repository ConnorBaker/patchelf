# Check the executable ELF file proofs

The archive contains the 89 Lean source modules used by the selected public file proofs. They compile directly against the ordinary Lake interfaces of the grouped package editor at commit `6fff451b0376ee9be4c33b5ba6a6ed4fc632bb61`. Extract it to read or reuse the sources. Each module has its original Lean name. [Proof sources](proofs.tar.gz) · [Buildable product and checkout instructions](../../README.md#buildable-source-and-independent-checks)

| Source in the archive | Public entry | File operation covered |
| --- | --- | --- |
| `SourceFile.lean` | `EnrolledFile.fromOriginal` | Change dependency indices using spellings already present while preserving the subscribed objects. |
| `CachePublication.lean` | `CacheFile.fromOriginal` | Apply a qualified cache erasure and dependency replacement with the enrolled object meanings carried through both. |
| `SpellingFileSource.lean` | `PrivateSpellingPublication.fromOriginal` | Materialize a common spelling for one or more occurrences. Prove the requested dependency and role reads, object retention, validity and cache absence on the output. |
| `LiteralSpelling.lean` | `PrivateSpellingPublication.Literal.published` | Connect normalized literal replacement arguments and an enrolled source certificate to the registered command's actual file commit. |

After building the candidate with `lake build patchelf`, run the checker from this directory. The argument is the candidate's `lean/` directory. The installed Lean or Elan executable must be on `PATH`. Python 3.9 or newer and the project's Lean 4.29.1 toolchain are required.

```sh
python3 check.py /path/to/lean-patchelf/lean
```

The checker creates and removes its own build directory. It verifies the archive, extracts the proof sources, checks the product's Lean sources and native Lake interfaces, recompiles every proof module in dependency order and asks Lean which files each import resolved to. Two archived proofs extend the existing `Patchelf.Elf` namespace. The temporary directory exposes their ordinary Lake dependencies by symbolic links so Lean can select one root for the whole namespace. Each resolved link must point to the expected interface under the actual product or CLI dependency. It checks the resulting proof interfaces against the captured graph and runs the fresh kernel on the command and four proof roots. The included declaration audit checks the 682 declarations visible under the 16 changed proof modules in the original proof-root import order. Every owned declaration must use only the standard axioms and pass the safety check. [Checker](check.py) · [Audit](Audit.lean) · [Actual source, import and interface hashes](bindings.json.gz)

The archive SHA-256 is `bb682297c7ca3bb5b3223e77bf1ea85f5bf8f1df41b1665b71a8499501b951d3`. An independent repack reproduced that digest. The checker rejected an altered archive byte, the prior commit’s spelling source paired with current interfaces, and a swapped server interface with every source held fixed. The archive entries have zero timestamps, fixed modes, ordinary file contents and sorted paths. Its 81,841 bytes contain 294,020 uncompressed source bytes and 5,524 physical lines. The complete graph, including `Patchelf.Main`, has 237 project modules, 40,567 physical lines and 513 distinct direct imports. The reference interfaces were produced by Lean 4.29.1 on Linux AArch64. [Whole-graph measurement](../word/cost.json) · [Clean native build, 682-declaration audit, fresh kernel and negative controls](verification.json)

Import order affected the ownership report even with identical sources and compiled interfaces. Importing `Patchelf.Main` before the proof roots reduced `OriginalSelection` from ten declarations to eight and `StoredPriority` from 23 to 22. Importing the proof roots first recovered the original sets, including the generated lemmas `Q.mk.congr_simp`, `thenQ.eq_1` and `give.eq_1` in `Patchelf.Elf.StoredNeeded`. With the command imported first, Lean reports `Patchelf.Elf.SourceInsertion.QueryTrace` as the owner of all three. The checker imports the command last and checks each ownership count. [Audited import order and expected counts](Audit.lean)
