# Source-qualified fixed-hash cleanup in complete ELF bytes

`NixReference.query file key` executes an exact 32-byte substring query over the complete byte array. For a registered 32-byte key, `query_iff_infix` proves agreement with the existing core `List.IsInfix` relation. The result concerns raw ELF content, independently of which ELF field owns an occurrence.

`qualify` consumes the original bytes, the actual scalar assignment list and an explicit list of intentionally retained starts. It checks:

- every original unregistered occurrence is covered by an affected write window;
- candidate matches near writes are either destroyed or registered.

Affected starts include the 31 bytes before every write and every start inside it. Thus a new reference assembled across the beginning/end of one write, or across two writes, is checked. Candidate values use the existing `poolCells` interpretation of the SAME `StoredNeeded.assigned` assignments. No constructed target or whole-target scan is an applicability input. The whole original occurrence scan is application source information; the bounded candidate checks are resources for this particular write plan.

`useful_absent` combines that resource with the original actual `Licensed src words reads` condition. It proves actual `DynamicRows.write` success, the emitted complete-file query is false, and every licensed retained read is unchanged. `emitted_covered` more generally bounds all remaining occurrences by the registered starts. `planned_query` proves intentional spelling from a source-computed planned word remains present, including a suffix moved within a pool. `live_query` reuses the previous actual `StringTable.lookup` infix law: retaining a decoded file-backed name containing the key entails query=true. Therefore absence and retention of that live name cannot both be requested.

This resource proves success of the shared scalar writer. Structural's separate typed-pool/local-span frame connects the normal typed fitting operation; it is not supplied here as a future target qualification. The original tests below establish byte correspondence for two actual files, rather than a universal typed serialization theorem.

## Actual originals and controls

Both installed originals passed the source-only resource and the independent complete emitted query. Source-computed `rewritePathRange` singleton emission exactly matches the complete fitting outputs already compared with C++:

| Input | Obsolete registered hash | Obsolete query | Intentional GCC query | Retained GCC start |
| --- | --- | --- | --- | --- |
| Nix CLI | `llaxmad0fxwg9a2izaw7bid76lnrnqcl` | false | true | 279747 |
| libnixstore | `sdfjjsa4m5m5pddbg7qqd7zymszfpnm3` | false | true | 551310 |

The exact request files, source/output digests and invocation records are in `originals.json`. The intended GCC key is `nhrkwapk0zzzmc8x1f2k24qpyz9gy5qb`. The source-side checks cover 789 and 620 local candidate starts respectively; the source occurrence query scans each complete original. The target query and equality in `Probe.lean` are finite replay assertions executed after source certification.

Eight controls pass: destruction across a write boundary; creation at its last byte; an uncovered old occurrence; intentional old retention; creation across two writes; registration of that new occurrence; file-offset-zero destruction; and equal-value overlap. Source refusal with an actual remaining/new occurrence is recorded separately from writer failure. `controls.log` preserves the outcomes. One initial diagnostic failed to infer an erased theorem argument; the corrected final probe is selected and both original runs pass. Private failed evidence remains unchanged.

## Exact source and costs

The new core is 146 physical lines. Three exact existing helpers are reconstructed from pinned Git sources by `helper-origins.json`: NoteMemoryView186, ProjectedSpellingPool60, LiveNameInfix64, giving 456 research lines in this root. The actual recursive compiler dependency cone is 14 project/research modules, 3772 physical / 3323 nonblank lines, recorded in `cone.json`. SDK sources are separate. Probe32 and controls21 are additional diagnostic source. No production source is retired and no whole-port concision claim follows.

All four research modules were freshly compiled against the source-bound `8d12764b` product parent with warnings as errors and the recovered Lean4.29.1 SDK. The six public laws use standard three axioms only. Production consistency is inherited from the parent's `bindings.json`, not independently re-established by this packet. All ten transitive production source files in this theorem root also match the current typed fitting candidate directory, recorded separately; this does not certify the whole later candidate.

```sh
python3 replay.py --lean /absolute/lean --repo /absolute/git-repo \
  --product /absolute/source-bound-product/lean --out /new/isolated-directory \
  --case /absolute/source /absolute/request 279095 757 \
    llaxmad0fxwg9a2izaw7bid76lnrnqcl /absolute/fitting-output
```

Without `--case`, the replay builds the exact four modules and runs the eight controls. It checks all ten production source digests and reconstructs the shared helpers directly from Git. It requires coherent supplied product artifacts and does not perform a native or broad product build.

## NAR boundary

This is a raw-file query, not a claim about arbitrary NAR scanner preimages, directory traversal or symlink targets. The separate [regular-file framing review](../installed-nix-version-needs/new-spelling/nar-regular-framing/README.md) (`4c99a2ce`) imports this exact query and proves a conditional framing bridge, with actual regular-entry evidence and a symlink counterexample. General Nix dependency correctness and loader equivalence remain outside this result.
