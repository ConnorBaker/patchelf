# Bounding the actual selected index

On the joint stored-index action at `f04c68c2f`, `PackageRpath.Stored.pick_below` gives a bound on the actual winner. Assume the preferred current index is below B and some member j of the site's candidate range below B decodes to the requested pair and passes the original acceptance function. Then the actual selection succeeds at a k below B. Acceptance may be arbitrary and later indices may also pass. The existing `unavailable` theorem discharges absence. The core Lean 4.29.1 lemmas `List.find?_cons_eq_some` and `List.find?_range_eq_some` distinguish a preferred hit from the first ascending candidate. This proof adds zero runtime code to the action.

For B=100, two original tables both have Z at 73 and 328. With both enabled and current 72, the actual compiled iterator returns 73. With current 328 it returns 328 despite the smaller eligible alternative. With current 72 and only 328 enabled it also returns 328. Enabling only 73 returns 73. These controls distinguish the current-index bound and the existence of an *eligible* small witness from representability alone. A third reader may use the bound for index validity. Its string value still has its own source conditions.

With the original successor and product tiers on LEAN_PATH, copy Bound.lean and Cases.lean into a temporary directory, prepend it to LEAN_PATH and run:

```sh
lean -DwarningAsError=true -o Bound.olean Bound.lean
leanchecker Bound
lean -DwarningAsError=true --run Cases.lean
```

The single proof module imports Stored. It uses the authorities verified by the sibling retained-index replay. The standalone cases do not enter the consumer.
