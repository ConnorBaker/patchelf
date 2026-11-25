# Ordered DYNAMIC rows on the selected editor

The ordinary name and number edits can share the meaning of insertion into the active table. For an old ordered list including its first terminator, a cut and a list of new rows, the resulting words are `old.take cut ++ added ++ old.drop cut`. A first DEBUG or FLAGS₁ uses cut zero. Names can use the head or the cut just before the terminator. The executable uses this equation both when checking permission to change a subscriber and when reading the named result. The patch also factors the word decoder over an elected section/program site. It uses the site already elected on the staged file and elects the site afresh on the returned file. [Candidate patch](unary.patch)

The source comparison quantifies over arbitrary bytes, operands, numeric writers, page options and old-section choices where applicable. It proves equality of the selected and candidate results for DEBUG, NODEFLIB, multi-name prepend, first-name selection and kept first names. Equality of the `Except` results includes the emitted bytes and refusal text. The cold comparison imports the candidate, regenerates the previous definitions from commit `10bfd8e4e`, and runs `leanchecker --fresh Equivalence`. The five public comparisons have only `propext`, `Classical.choice` and `Quot.sound` in their reported axioms. [Laws](Equivalence.lean) · [Replay](replay.py) · [Recorded checks](comparison.json)

## Which storage does the command consume?

One GNU-linked DSO exports `resident`, returning 17. That spelling supplies a first SONAME without requiring new string-pool bytes. The probe builds three versions with zero, one or four spare dynamic rows, edits each version with and without `--no-clobber-old-sections`, and calls the exported function from every result. The selected and corrected candidate produce identical bytes for all 18 requests. With the old-section option the dynamic section sizes in bytes are as follows. [Linked inputs and commands](spare.py) · [Hashes, active tags and spare counts](spare.json)

| Original spare rows | Original bytes | First DEBUG | First NODEFLIB | First SONAME |
| ---: | ---: | ---: | ---: | ---: |
| 0 | 112 | 128 | 128 | 128 |
| 1 | 128 | 144 | 144 | 128 |
| 4 | 176 | 192 | 192 | 176 |

With four spare rows, the numeric outputs retain four spare rows and the name output retains three. Without the old-section option all three consume one spare and keep the section at 176 bytes. A separate consumer can inspect the section extent after either edit. A constructor chosen solely from the number of added active rows would need to account for this difference to preserve the selected bytes. Both physical writers remain in this candidate. [Original selected source](../../../../../editor/Editor/Dynamic.lean) · [Probe results](spare.json)

## What the size reduction buys

| Source against selected | Ordinary Lean lines | Total maintained lines | Total byte change |
| --- | ---: | ---: | ---: |
| Selected | 4,187 | 7,541 | 0 |
| Only the independent encoding proof | 4,184 | 7,535 | −329 |
| Shared row interpretation and encoding proof | 4,188 | 7,539 | −194 |

The smaller control moves the already established width of each encoded word from the wire proof module to its earlier consumer. Lean core’s `List.foldl_hom` maps the encoding fold to a size fold and `List.foldl_add_const` calculates its length. The original constructive row proof module compiles with this change alone. Against that control, sharing the row interpretation costs **four lines and 135 bytes**. This experiment supplies no measured reduction attributable to sharing, no newly admitted command, and no retirement of a writer. The proof-only patch changes no executable definition. [Control patch](folds.patch) · [File deltas](comparison.json) · [Pinned core lemmas](https://github.com/leanprover/lean4/blob/v4.36.0-rc2/src/Init/Data/List/Lemmas.lean)

The first combined build made the site an optional argument of public `prefixWords`. The earlier proof applications still elaborated, but the cold registry detected a changed serialized statement. The corrected build retains the public unary reader and restored the 37-root type digest. Compilation of the two directly affected proof modules alone missed the first regression. [Registry](../../../../../editor/proofs/Audit.lean) · [Rejected binary and digest](comparison.json)

Run `python3 -B replay.py` from this directory to rebuild and kernel-check the comparison. Supply `--built-editor /path/to/editor` to reuse a build matching the recorded digest. Run `python3 -B spare.py /path/to/selected/patchelf /path/to/candidate/patchelf` to repeat the DSO observations on an ELF64 GNU host.
