# Bounding the actual selected index

On the joint stored-index action at `f04c68c2f`, `PackageRpath.Stored.pick_below` gives a bound on the actual winner. Assume the preferred current index is below B and some member j of the site's candidate range below B decodes to the requested pair and passes the original acceptance function. Then the actual selection succeeds at a k below B. Acceptance may be arbitrary and later indices may also pass. The existing `unavailable` theorem discharges absence. The core Lean 4.29.1 lemmas `List.find?_cons_eq_some` and `List.find?_range_eq_some` distinguish a preferred hit from the first ascending candidate. This proof adds zero runtime code to the action.

For B=100, two original tables both have Z at 73 and 328. With both enabled and current 72, the actual compiled iterator returns 73. With current 328 it returns 328 despite the smaller eligible alternative. With current 72 and only 328 enabled it also returns 328. Enabling only 73 returns 73. These controls distinguish the current-index bound and the existence of an *eligible* small witness from representability alone. A third reader may use the bound for index validity. Its string value still has its own source conditions.

The selected default validator actually uses such a bound. At `027bebb85:lean/Patchelf/Elf/ElfFile.lean`, `dynstrIdx` looks up a section *by name*. If present, `dynamicStringRefsValid` checks each string reference against its size. The runtime and section-linked readers instead decode the requested text through their own tables. In an independent run of the public `--apply` interface on the AArch64 DSO, a third named table containing 29 zero bytes admitted the original index 27. Requesting the stored suffix `RIGIN` changed only the tag at 65,248 and value at 65,256, to 15 and 29 respectively. Both files loaded and returned 37 with the private dependency available. Ordinary 027b `validate` passed on the source and reported `ParseError.dynamicOffsetOutOfBounds` on the output. Extending the named table to 30 bytes admitted index 29 even though that table read the empty string there. Removing its name also admitted both files. The cap-29 source/output SHA-256 values were `eb99d70337e8af728f1ebba81d6c01072c502bab63842eedd78b5aa18bb6fd6d` and `81f384f00bb5c81babd9744d1d7ff0246a4340824c3eaff39fe8833c800fc7f0`. [Direct application](../README.md#apply-to-a-file) · [Original DSO generator](../../independent-readers/fixture.py).

With the original successor and product tiers on LEAN_PATH, copy Bound.lean and Cases.lean into a temporary directory, prepend it to LEAN_PATH and run:

```sh
lean -DwarningAsError=true -o Bound.olean Bound.lean
leanchecker Bound
lean -DwarningAsError=true --run Cases.lean
```

The single proof module imports Stored. It uses the authorities verified by the sibling retained-index replay. The standalone cases do not enter the consumer.
