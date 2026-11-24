# Complete public argv behavior across the two representations

For every list of raw byte arguments, the historical command and the grouped command give the same IO computation at mainBytes. This covers arbitrary inputs, output paths, effectful response/map operands, diagnostic order, earlier file publication, read and write errors, and early informational exits under the same filesystem primitives. There is also a text-entry equation. Neither statement assumes that parsing or editing succeeds. [Public statements](Public.lean.in) · [Pinned reconstruction](materialize.py)

The record projection interprets six switch memberships and copies every other field. Every old command has a representative. For any raw or text words, any candidate starting state, and any effectful continuation taking the parsed historical result, the parser correspondence is

```lean
(Legacy.options c.legacy words >>= k) =
  (options c words >>= fun result => k (result.map Command.legacy))
```

The proof uses the original rule text twice. One copy has the original record. In the other, the six Boolean assignments become their corresponding insertions. Functional induction yields 52 cases. The effectful branches run the same primitive before invoking related continuations. A second theorem equates the latter recursion to the actual final parser at every state, including raw words and unknown filenames. Together they give the equation for all original and grouped states. [Record representation and its right inverse](../transport/README.md) · [Original-to-projected grammar](Projection.lean.in) · [Actual parser control flow](../control-flow/README.md) · [Composed equations](Argv.lean.in)

The command continuation reads the file, interprets its options, and may publish the output before processing the next file. Equality after the original interpreter print includes all six regrouped flags. Equality at the header stage then includes that print and any earlier failure. Applying the parser correspondence to the ordinary file continuation gives equality of public IO. Native execution on normal linker packages independently checks the external primitives on concrete inputs. [Edit and public file continuation](../proofs/PrintTransport.lean.in) · [Original definition extraction](../proofs/editing.py) · [Print success and refusal in real processes](../implementations/print-before.json) · [Observed writes across 68 commands](../observations/README.md)

The migration proofs are research clients. The registered distribution is 7,124 Lean lines for the grouped parser and 7,129 for the selected parser with identical proof factoring. All 33 registered roots have the same axiom sets. One type elaborates a different private record representation. The explicit print-before-edit transport covers that change for all files and requests. [Complete costs and type comparison](../proofs/README.md) · [Array performance and preservation](../implementations/README.md)

Retaining the migration witness adds 153 authored Lean lines of proof fragments, 128 Python lines for the original declarations and their projection, and a 53-line isolated replay driver. The single generated Lean module has 1,031 physical lines including the 381-line candidate Main and the original definitions it compares. This research witness earns its cost by proving complete public IO equality; its source is separate from the 7,124-line registered distribution. With the pinned SDK on PATH, replay.py reconstructs both sources from Git, builds the actual candidate executable and checks the complete module again. [Replay](replay.py) · [Independent check](../proofs/README.md)

A cold archive reproduced the AArch64 executable 5782dd34 and the independently checked module 136d969b. The six reported public and intermediate declarations depend only on propext, Classical.choice and Quot.sound. The fresh kernel exited successfully. [Cold build and verification receipt](receipt.json)
