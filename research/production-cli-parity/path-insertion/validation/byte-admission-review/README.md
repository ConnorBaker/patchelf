# Independent byte-indexed insertion review

On the pinned AArch64 `true` and `apt`, the certified constructor and the ordinary 87ac76c executable emitted byte-identical files for all three operands: invalid UTF-8 `7aff`, actual UTF-8 `7aefbfbd`, and literal `$ORIGIN/lib`. Each file passed the production typed validator. The section-linked and independently LOAD-mapped readers agreed on every old ordered reference and the new RUNPATH's exact bytes. The six outputs are pairwise distinct within each source. The source qualifier refused `7a00ff` before creating an output. This finite check passes NUL to the pure qualifier; a POSIX argv element cannot contain NUL. [Independent outputs and hashes](results.json) · [Actual reader check](Review.lean) · [Native argv replay](replay.py)

The source admission computes from the existing file, operand bytes and proposed placement. It inspects source headers, rows, LOAD/pool roles, NUL-freedom, room for another DYNAMIC entry, and compatibility of proposed writes with retained reads. The theorem derives success of the real writer, target validation and both re-elected string views. The proof of literal main dispatch for ambiguous sanitized arguments additionally requires successful retrieval of the raw bytes at operand index 2. The reached-file condition equates a successful read of the literal input to the admitted source and preserves earlier error branches; it does not guarantee successful filesystem publication. The reader projects four kinds of strings: NEEDED, SONAME, RPATH and RUNPATH. This scope differs from arbitrary ELF metadata or complete loader behavior. [Source and theorem patch](../byte-admission/byte-index.patch) · [Earlier raw-boundary comparison](../raw-operand/README.md)

The old String theorem's entire conclusion still typechecks for the UTF-8 specialization. The old premise indexed admission by `s : String`; the migrated premise indexes it by `s.toUTF8`. Low-level callers that construct admission must adapt that argument. The String-facing `writeExample` still performs encoding internally. [Compiled compatibility client](StringContract.lean)

For each file I trimmed the declared PT_DYNAMIC file and memory sizes and corresponding section size to the first terminator, preserving every active row. The sufficient source qualifier then refused with `spare dynamic slot`. Actual production 87ac76c still wrote a fallback output whose freshly printed RUNPATH is `7aff` in both cases. This establishes a concrete boundary of the useful family on the same two systems' binaries. [Mutations and replays](replay.py) · [Source and output hashes](results.json)

Independent verification rebuilt 42 source-reverse research modules and reused 16 source-transitively identical modules from the established 87 parent, without rebuilding production. The 58 research modules' 170 direct compiler bindings and artifacts matched the portable candidate. All 1,916 owned declarations used only the three standard axioms. The first setup omitted the unchanged LiteralDash private/server/IR facets, which Lean detected as a missing module data file. The successful isolated setup supplied hash-matched parent facets. [Build and measurement](verification.json) · [Pinned candidate and replay](../byte-admission/README.md)

Tracing and counting full project source imports reproduced 33,662 physical lines for the shared byte-indexed caller, 33,745 for the prior text plus finite raw comparator, and 33,536 for text alone. Thus there are 83 fewer lines against the paired comparator and 126 more against text alone. The new family also expands useful-source coverage. There is no production code retirement. [Counts](verification.json)

Use the 87 production build, the candidate's verified research imports and Lean 4.29.1. The final directory must be fresh.

```sh
python3 replay.py --lean "$sdk/bin/lean" --imports "$verified/olean" \
  --production "$production/lean" --binary "$production/lean/.lake/build/bin/patchelf" \
  --true /usr/bin/true --apt /usr/bin/apt --out "$fresh"
```
