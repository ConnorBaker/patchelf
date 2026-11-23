# A sufficient source condition for shortening an ELF interpreter path

The comparison against `95ebe14bf252314c4acd81690b6769db3a32c7ac` establishes a changed-file result for the first in-place, strictly shorter placement. For any original byte array and request admitted by `Editor.Source.shorter`, the actual public `Interpreter.set` in the comparison returns the certified bytes. On those bytes the section-counted name, printed first-NUL name, Linux PT_INTERP pathname and readable LOAD-mapped name all return the request. The theorem ends at the pure byte operation. Main's filesystem effects and execution of the requested interpreter remain separate. [Public constructor](Change.lean) · [Three source changes against the immutable product](candidate.patch)

The constructor elects the old .interp section, first PT_INTERP, ownership and private prefix on the source. It requires a nonempty, NUL-free pathname at the original virtual address that fits in that prefix. The ordinary writer supplies the proposed assignments after checking original metadata and payload permissions. The qualifier nominates each future table by retaining every original row and changing only the designated length and extent. For each actual field read it requires either its original bytes and value or a complete eight-byte little-endian assignment encoding the nominated value. A partial overlap of a scalar causes refusal. The unchanged first 64 bytes and shstrtab, independently nominated tables, and original section-name indices determine name selection. The candidate's last assignment and the original in-bounds slot imply the new payload bytes for every admitted request. Applicability performs no parse, SET, validation, or pathname lookup on emitted bytes. Those calls appear in the proof conclusion. [Scalar licenses](Field.lean) · [Table acquisition](Acquire.lean) · [Section selection](Selections.lean) · [Last write](Payload.lean)

The actual one-pass header loop uses a single row decoder with one callback per scalar. The ordinary callback reads the encoded field. The proof callback receives the same width and offset together with the projection from the independently nominated ELF row. Lean's core monad and array laws equate the original array traversal to a list traversal in the proof. A separate all-input equality covers original row decoding successes and failures on the literal frozen code. The all-input correspondence of the two complete resize searches is separate from the registered successful placement. The proof checker iterates the proposed writes at each participating field. It repeats metadata acquisition in addition to the ordinary command's fresh validation. [Row traversal](Rows.lean) · [Original reader equality](original-reader.proof) · [Replay](replay.py)

## The earlier LOAD can acquire a newly shorter range

The original AArch64 GNU-ld executable has a 43-byte interpreter field at file offset and virtual address 456. On the modified originals, a seven-byte readable LOAD now precedes the original LOAD. Selection by the whole 43-byte range skips it. Selection by a seven-byte range can pick that earlier row, so original coherence and private capacity do not alone establish the mapped result. The same backing at offset 456 succeeds. Backing at 65,992 conflicts with the effective later page mapping. An eight-byte name including the NUL no longer fits that earlier segment. [Assembly source](guest.s) · [Exact fixture construction and SHA-256 checks](replay.py)

| Original | `/bin/x`, 7 bytes including NUL | `/bin/yy`, 8 | `/bin/zzzzzz`, 12 |
|---|---|---|---|
| Ordinary GNU executable | Certified at 456 | Certified at 456 | Certified at 456 |
| Earlier LOAD with same backing and blocked fallback | Certified at 456 | Certified at 456 | Certified at 456 |
| Earlier LOAD with alternate backing | Source declines. SET moves to 608 | Certified at 456 | Certified at 456 |
| Earlier LOAD with alternate backing and blocked fallback | Source declines. SET reports no private LOAD-backed range | Certified at 456 | Certified at 456 |

Ten admissions yielded the exact public output; all eleven successful public outputs passed the four observations. The profiles distinguish genuinely impossible first placement from failure of the entire search. This comparison includes neither a qualified longer-path placement nor all realizable shorter placements. An ELF may also preserve a value across a partial field overlap that this qualifier refuses. [Actual outcomes](cases.txt) · [Complete output digests](outputs.sha256)

## Cost and decision

The nine ordinary product Lean sources including Main total 1,871 physical lines at the frozen revision. In the comparison they total 1,898. The eight consumed proof modules add 354, for a combined 2,252, or **381 additional lines**. The 22-line fixture driver, 19-line all-declarations audit and generated migration-only reader comparison are outside the public theorem. The migration check uses the literal frozen row function plus its eight-line proof tail. Merging the eight proof files and removing repeated imports and namespace delimiters also compiled privately at 325 physical lines, giving 2,223 combined. Both organizations retain the ordinary validators and realization methods. No prior operation or completeness proof is retired at this coverage. Keep the compact original program selected. The reusable change for the later class and endianness design is the decoder callback. Rebinding this source theorem to those newer executable readers remains open. [Measured product changes](candidate.patch) · [Checked public implication](Change.lean)

## Reproduce

From the research checkout run the following with Lean 4.29.1 and its `leanchecker` on PATH. The fixture used the Ubuntu AArch64 GCC 13.3 and GNU ld 2.42 toolchain. Set `AARCH64_CC` to select that cross compiler on another host. Python 3, Git and GNU patch are required. The run checks the Lean commit, extracts only the named revision's editor sources in a temporary directory, compiles every product and proof module with warnings as errors, checks the kernels, reconstructs the four original files and compares the verdicts and complete output bytes. The verifier removes its directory on completion.

```sh
python3 research/compact-editor/strict-shorter/replay.py
```
