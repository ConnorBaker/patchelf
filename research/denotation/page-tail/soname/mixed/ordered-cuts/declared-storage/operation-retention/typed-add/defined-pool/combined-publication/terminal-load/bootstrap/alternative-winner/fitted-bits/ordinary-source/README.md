# Fitting SET from the original file and its executed bit

The original GNU AArch64 input and the requested spelling suffice to compute licensed words for the existing slot, prove ordinary wire validation on their emission, and derive the exact fresh operand and exit bit of the five-instruction entry. On the watched fixture, registering that bit and supplying its one-byte original location as a placement hint changes the actual SET result from 67,081 to 2,049 bytes. Both files exit 0. This is an unselected ordinary caller trial against 15113183. A second pair of publication checks remains outside the source implication.

## Source and command boundaries

* `LicensedFitting.original` acquires the original singleton path, original `versionSlotFrom` resources and actual tag/text assignments, and checks their license. It interprets the original ELF64 little-endian AArch64 entry under the existing Linux-main activation. The registered five instructions have a contiguous backed 20-byte source, with one byte of backed operand. It frames the elected header, ordered programs and instructions, then reads the **proposed value** at the original operand position. `Fitted.produces/observed/retained` derive successful conversion, the fresh reader's triple and equality of the executed bit. No target read supplies these fields. The interpretation here covers that machine code and loader activation. [Acquisition](Acquire.lean) · [Read transport](EntrySource.lean) · [Actual reader](EntryCore.lean)
* `LicensedFitting.wire` uses the original header, modeled sections and named pool, original declarations/frames, pool termination, payload bounds, nonoverlap and permitted scalar assignments. It returns a proof of actual `validateBytes (emit src r.words) = .ok ()`. Moving the original GOT offset back one byte distinguishes this obligation. Slot and machine certificate still succeed, the wire qualifier refuses, and the actual writer diagnoses overlapping output sections. [Source wire derivation](FitWire.lean) · [Source and wire outcomes](final-wire.log)
* `context` derives the actual registered bit check. `afterGuards` also requires an original typed parse, `preparePoolPublication` to return the same emitted bytes with a warning, and `PathOccurrences.check` to accept those bytes. Its validation premise can be supplied by `wire`. The two remaining checks consume the emitted candidate. They are exposed as conditional hypotheses, and receive no credit as original eligibility. The first includes cache publication and the ordinary header/program, relocation, load-tail and startup checks. The second reelects path occurrences/meaning and invokes the existing retention policy. The historical whole-publication qualifier has an additional source restriction: the split of these 2,049-byte fixtures has a 1,424-byte body, so its required equality to the whole original fails. Importing its 61 further proof modules would not discharge that condition. [Conditional command bridge](AtCommand.lean)
* `reached` opens the actual `flagFile` source read. Once that read, the request discriminator and the opted-in producer succeed, the remaining IO is exactly `writeAccepted`, including write, metadata and warning errors. Failure to select the hint branch proceeds to the prior chooser. A selected destination that is a directory gives errno 21. The 36 process cases call `runFlags` itself with an explicit consumer and placement-hint configuration. They establish finite ordinary publication and user-visible results; there is no general original-source-to-successful-runFlags theorem in this packet. [IO equation](Reached.lean) · [Normal runner](Trial.lean) · [Exact outputs](matrix.json)

## What the hints and declared readers distinguish

The 36 commands cover six original executables in six configurations each (five ordinary SETs varying hints and observed value, one forced SET with the whole-byte placement hint and bit observation). All 32 returned programs were executed; four refused commands kept the original destination sentinel. The source driver separately tested nine originals, three hints and both modes. The wire driver tested five originals in both modes. [Source runs](final-source.log) · [Wire runs](final-wire.log)

| Original and request | Observed outcome |
|---|---|
| Watched suffix, SET x | Hint at file 343 preserves the executed byte 114, uses stop 2 and returns 2,049 bytes. A hint displaced by one byte falls through to the 67,081-byte result and the same exit 0. |
| First character, SET x | The operand changes from 47 to 120. Both have bit 3 set. The empty hint licenses the fitted stop 14 and proves the new bit. A whole-byte hint on that site declines fitting. The existing chooser still succeeds for the bit client. Registering equality of the entire operand causes a transactional refusal. |
| Declared SONAME at old path +2 | All three source hints select stop 2 and actually preserve the declared suffix. Its support applies even with an empty hint. |
| Declared opaque program range | Its byte at file 341 refuses the slot and ordinary compaction; shifting to 340 admits the fit and the 2,049-byte program. |
| Two equal SONAME spellings, SET abCdef | The source pair differs only in the SONAME index (16 or 31). The inherited text-based scan denies the fit for both. Actual commands with the bit client return 2,049 and 67,089 bytes respectively; both execute with exit 0 under the registered bit. Equal text does not identify a physical source resource. The independent [linked × mapped index experiment](../role-index/README.md) exercises the more precise election and distinguishes it again from executing a registered read. |

## Matched cost

| Roots | Modules | Physical source lines | Direct project imports | Interface/IR facets |
|---|---:|---:|---:|---:|
| Normal Main | 148 | 35,173 | 350 | 592 |
| Main + original slot and bit | 152 | 35,529 | 357 | 596 |
| Main + original wire qualification | 175 | 39,104 | 402 | 628 |
| Main + wire + conditional file publication | 178 | 39,194 | 407 | 631 |

The existing chooser had 35,135 normal lines. This trial adds 38 there and 4,059 across the full reported union. Two production sources change and their actual reverse has 18 modules. The fixture-only operand hint driver makes the replay binding roster 179 modules. The validation proof uses 20 historical external source modules and three proof-only product modules including ByteRoundtrip. These are charged once in the unions. No duplicate normal native build was required. A closed-file kernel reduction trial on a single 2,049-byte literal consumed 3.58 GiB without closing the goal in 15 seconds; a bounded CBV retry reached its simplifier limit. Neither is counted as a proof or an impossibility result.

## Replay

Use AArch64 Linux, GNU binutils, Python 3, the Lean 4.29.1 SDK bin directory, the product Git repository containing 15113183, and a lean4-cli Git checkout with 7802da01. From this directory:

```sh
python3 base.py "$NEW_EMPTY_DIR" "$PRODUCT_GIT" "$CLI_GIT" "$LEAN_BIN"
python3 replay.py "$PRODUCT_GIT" "$LEAN_BIN" "$NEW_EMPTY_DIR"
```

The first command reconstructs 148 source-bound interfaces and verifies the 592 facet hashes. A previous matching base can be reused. The second applies the trial patch in a temporary directory, compiles the causal reverse and proof sources, checks every recorded source, direct import and facet, runs leanchecker on Acquire, FitWire and AtCommand, and executes the three suites of controls. The parent fixture generator fixes the original GNU-built hash. No archived executable or private scratch directory is required. [Bindings](bindings.json.gz) · [Exact two-file change against the parent product](product.patch) · [Rebuild](replay.py)
