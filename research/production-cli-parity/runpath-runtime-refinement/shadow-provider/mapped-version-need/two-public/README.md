# Two simultaneous dependency replacements through the public command

At production revision `eed16cfa19699af010f55ccafcdfa1b830ea576c`, the following command swaps the two original spellings in one invocation. The parser constructs the pair for the second option first. The keys differ, so the two associations coexist. Output publication follows the ordinary debug, file-read, write, executable-mode and exception-handling actions of the command. [Actual argument interpretation](sources/ForeignArgs.lean) · [Reached IO action](sources/ForeignIngress.lean) · [Literal specialization](sources/Swap.lean).

```sh
patchelf --replace-needed libchoice.so other.so --replace-needed other.so libchoice.so --output published.elf input.elf
```

`literal_swap` is the outer composition theorem. Given the pure foreign writer's answer, its retained-operands law, a source cache trace licensed for the proposed writes, and the byte content of any successful reached input read, the literal process command equals the specified publication action on the same IO world. The raw argument bridge handles indices 2, 3, 5 and 6. Its ASCII specialization acquires a witness for the two operand decodings and ordinary output path from these three fixed CLI strings. A concrete filesystem error can still cause the publication action to fail. Establishing the pure writer and its full retained-operands law from original ELF geometry belongs to the inner producer. [Pure output to public file](sources/ForeignFile.lean) · [Full process bridge](sources/ForeignMain.lean) · [Executable spelling acquisition](sources/LiteralWitness.lean).

`NoteSelectors.checked src ws` computes one part of the retained-operands law from the source and the proposed word assignments. For each page size and each program-header use it derives the same source and emitted note meanings, including ordered descriptor bytes. The qualifier protects the elected header geometry, PHT rows and NOTE areas. Protecting whole rows and areas is a sufficient realization policy. On the recorded AArch64 GNU true, modifying offset 700 admitted two note records for each role at each of five page sizes. Changing the word at offset 612 was refused and the unconstrained emitted file's actual note meanings differed. The two i386 public fixtures have empty NOTE groups at 4 KiB. [Selector equations](sources/NoteSelectors.lean) · [Source capture](sources/NoteFrameCapture.lean) · [Actual retained checker](sources/NoteByUse.lean).

The independently replayed public outputs match the source-specific witnesses. The two fixtures require 12 and 10 original assignments and five cache-query spans each. They are generated i386 samples stored here as two small compressed pre-edit inputs. Their digests, full argv and the emitted digests are recorded. Native provider execution and whole operation semantic evidence are separate from this particular IO adapter. [Public receipts](public-native.json) · [Source-only control](sources/PublicControl.lean).

Reproduce against the pinned, built production checkout with Lean 4.29.1. Give the runner a Git repository containing the historical research objects. All private-directory roots are supplied by the caller. The optional GNU NOTE control requires the exact recorded AArch64 coreutils input. The script uses a fresh private directory for the complete additional source graph and checks the emitted file digest when using an independently rebuilt executable.

```sh
python3 replay.py "$RESEARCH_GIT" "$PRODUCTION" "$SDK/bin/lean" "$WRITER" --gnu-note /usr/bin/true
```

The local public proof sources occupy 355 physical lines, including the eight-line inherited literal dispatch lemma. Three NOTE modules add 150. Four runnable control sources occupy 39. The replay also compiles four cited prior research sources and imports the production closure. These counts measure additional source in this package. No production source was retired. [Build order and exact imports](replay.py).
