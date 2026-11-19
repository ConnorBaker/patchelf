# Reviewing an ELF transformation

Use this procedure when designing or revising the meaning, applicability or realization of an ELF operation. Record the answers where the architecture decision is made. Routine edits can reuse the existing decision.

1. **State the user’s question.** Name the operation, supported objects, consumers and what equality means to them. Explain observable order, identity, aliases and external context wherever they matter. Cite the consumer or upstream behavior that motivates each disputed observation. Mark interpretation choices and profile restrictions explicitly.
2. **Calculate a consequence.** Write the meaning of the primitive in familiar terms and state what the existing executable interpreter reads. Use those definitions to derive a construction obligation or show that some inputs cannot be realized under the stated constraints. A short signature whose content lives in unexplained predicates still needs this work.
3. **Try to break the meaning.** When placement independence is claimed, vary the layout with the meaning held fixed. When retention is claimed, try a distinguishable case such as a shared reference, different owner or conflicting external consumer. Check whether equivalence survives the supported operations. Identify which conclusion would change after a failure.
4. **Check the construction at its caller.** At acceptance, independently useful source/request/resource conditions must imply actual success. Interpret the emitted bytes using the same reader that defines the promised observations. State exactly which observations the theorem covers, any runtime checks and the limits of the profile. Preserve the command, input identity, request, and counterexample. Distinguish worked algebra, finite execution and general proof.
5. **Decide whether to continue that approach.** Compare the complete affected caller and proof scope and, when relevant, actual runtime. If another helper merely certifies a placement already chosen, identify which open semantic obligation it advances before extending it. A counterexample to the model calls for revising the model. A realization failure may instead call for another layout or an explicit restriction. Record the decision, including rejected approaches.

### A worked distinction

For one dynamic string pool with deterministic NUL-terminated lookup, replacing NEEDED `shared` with `relocated` while retaining SONAME `shared` imposes two equations on that pool. Equal output indices would give equal lookup results. Since the two required texts differ, their output indices must differ. Either index can move, and a valid existing string may be reused. The argument establishes neither distinct allocations nor sufficient resources for a complete edit. The same numeric index in two independently selected pools would carry no such implication. Distinct indices can even share bytes: in the NUL-terminated text `libshared`, indices 0 and 3 read `libshared` and `shared`.

In the checked ELF64 little-endian fixture, both source indices are 100. The emitted NEEDED index is 116 and the SONAME index is 100. The source SHA-256 is `a57548a13f99c93612d91cd358c90391a4b099f3c100b13d5f6637039ab2526c` and the emitted SHA-256 is `edf4d6c50711076374e3951893fb5fb680230e6cc6922543895578d0e87b0cf8`. This finite witness exercises one choice permitted by the equations. The no-spare DYNAMIC move still needs its own derivation and source-success proof.

The [leading-path experiment](dynamic-path-window/README.md) applies the same procedure to placement, including a necessary alias break derived from the emitted reader and a representation that satisfies the additional page observations.

### Recording a decision

The integrator keeps the operation and equation in the architecture map, the decision and evidence in the decision log, and the open obligation, responsible reviewer and next action in the controlling plan. Record recurrences against the existing failure pattern. Before reporting a checkpoint, compare these records with the code, actual reviewer status and scope of verification. A link or a passing build cannot check that the statement captures the users’ intent.

Method sources include Conal Elliott’s [Denotational design with type class morphisms](https://conal.net/papers/type-class-morphisms/) and the local *Type Theory Forall* interviews, especially episode 21 at 01:40:16 (equality), 02:02:41 (derivation) and 02:22:47 (proof-relevant recognition). The procedure and ELF example are this project’s application of those ideas.

### A placement bound needs a competing realization

When deriving an output budget, identify the class of layouts in the minimization. Test the same requested and retained meanings on the smallest competing layout available. For leading-path removal, keeping the original backing works at 4 and 16 KiB on the trial source. At 64 KiB it becomes possible again after a single separation of the writable backing. Interpreting the semantic result across a second edit exposed an allocation that a one-edit append experiment could miss. Also vary which consumer observations are elected. Requiring a nonzero LOAD-selected PHT address in body-only mode excluded a source without any such address. [Derived bounds, competing layouts and controls](dynamic-path-window/backing/README.md).

### Follow the owner, then challenge shared storage

If the reader binds a program or section owner, carry that binding into construction. Vary the owner's ordinal, allocation flag, address, and capacity independently. After a row-level theorem, run the next actual consumer on the same bytes. Two nonoverlapping writes can still change a third party's observation. If two consumers share a byte, derive the value each requires there. Test an overlapping equal-value case and an alternative representation at the same byte budget. Distinguish meanings that retain raw table order from those that retain only the selected role or address. [Worked DYNAMIC and linked-pool example](dynamic-path-window/backing/selection/README.md).

### Derive the layout search from the readers

Consider the surviving text `t` at string-table index `i`. Its consumer requires the bytes `t ++ [0]` starting at `pool.offset + i`. Two references can overlap and still agree on every shared byte. For each candidate sink, interpretation of the source header writes gives the prospective byte values. A row exchange merely changes which of these values each position sees. If one required byte fails in fixed order, any successful single exchange must include the row containing that byte. This deduction eliminates all pairs that omit the row. It holds independently of whether the text came from DT_NEEDED or a version requirement. [Executable selection and proof](dynamic-path-window/backing/selection/association/ByteDemandChoice.lean).

Check the boundary of this calculation. Preserving every enriched DYNAMIC entry establishes one component of path removal. A separate version-need filename can refer to the very same header storage. It can change while the enriched entries, selected PHT address and RX bytes all agree. Identify every elected consumer before treating a feasible solution to its byte equations as feasible for the public operation. Compare the whole proof and caller costs before adopting the approach. [Experiments and scope](dynamic-path-window/backing/selection/association/README.md).

### Reuse the external question across edits

Identify a section through its source role, then interpret a symbol against that owner in *each* file. On a rehome, the string table itself can acquire a new address. Successful dynamic-name queries alone never read its static section symbol. For an inverse edit, preserve the external payload selected in the original source, even when the intermediate DYNAMIC has moved and its new neighbor is different. Test an input on which a retained payload and a repaired root denote the same word. That overlap requires their requested values to agree for any realization that preserves the alias. [No-spare insertion, static section-symbol correction and shared-word control](dynamic-path-window/insertion/README.md).

Prefer a meaning that can answer a question about one file before asking whether two files agree. In the no-spare experiment a validated GNU table now computes a canonical role-sensitive query and certifies agreement with both actual lookup functions. Equality of views then implies agreement for every query. The ELF path request changes the ordered component of the same view used to judge emitted bytes. Keeping the old pairwise validity proof and wrapping it in a record grew the two modules from 207 to 264 lines; deriving the two-file comparison from one-file meanings takes 209. This comparison includes the retained diagnostic adapter. [Actual denotation and all three costs](dynamic-path-window/insertion/README.md).


### Vary an input between the arithmetic boundaries

A layout test with zero, partial and full reuse missed a validity condition because all three chosen starts were 8-byte aligned. Keep the same meaning and change the first occupied byte by one. Compute both the theoretical minimum and the minimum permitted by the declared element alignment. Then apply the inverse under a declaration stronger than the element stride. Compare competing layouts under the same certifier, including a later free interval. [Worked alignment counterexample and correction](dynamic-path-window/insertion/placement/README.md).

### State which alignment observation the request preserves

For the same source, an edited string pool at 1730 with alignment two and at 1729 with alignment one both satisfy the current path effect. A caller electing the original declaration can distinguish them. Compute padding from the latter caller's observation. Requiring either physical destination in the path request would hide the distinction. The writable owner of DYNAMIC provides a separate derivation: the source's actual file origin and word alignment determine the residue of the owner's file and virtual starts. Reusing that owner lets a single extension align both coordinates. [Counterexamples and proofs](dynamic-path-window/insertion/placement/README.md)

### Vary what the observer can distinguish

Ask two questions of each proposed source condition. Can it admit an input on which the real byte interpreter fails? Can it reject an input on which all promised observations succeed? The enlarged RX virtual end answers the first question. The source fits its start and size into individual words even when their sum is too large for the reader. The GOT overlap with a LOAD memory-size slot answers the second. Writers disagree on that slot, yet the winning value satisfies the reader and the public caller accepts it. The construction theorem therefore uses an inclusive bound on the exclusive end and declares memory-column compatibility as a restriction of its source domain.

A successful ordered-entry observation can coexist with a failed code-permission observation on the same file. Tests must identify the observer, input digest and request to establish either result. [Source-qualified theorem](dynamic-path-window/insertion/placement/SourceInsertionMeaning.lean) · [Seven exact controls](dynamic-path-window/insertion/placement/runtime-source-controls.json).

### Testing a proposed semantic equality

Use mathlib's Function.FactorsThrough to ask whether equal observations force equal answers to a particular operation. Test both a positive law and two actual source files with equal interpretations and different answers. For containment, vary multiplicity, empty queries and the timing of permission checks. [ELF placement witness and interval proofs](prior-art-and-library-reuse.md)

When a mathematical allocator counterexample suggests a new resource guard, try to realize it through the current source reader. In the protection comparison the bound followed from the position of the original positive DYNAMIC table. Its first byte already terminates reusable slack. [Source admissibility and resulting construction law](dynamic-path-window/insertion/placement/comparison/protection/README.md)
