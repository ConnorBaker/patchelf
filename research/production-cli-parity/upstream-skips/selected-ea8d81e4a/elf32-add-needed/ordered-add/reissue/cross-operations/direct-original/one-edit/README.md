# One dependency edit for the two observers

The selected comparison, `912e9c71f720acba80fd6ded84fa51b76ca7d18b`, combines the common-index/suffix chooser from b69ced87 with fb64950e’s shared role checks and counted-operand cache handling. `flagFile` constructs one `OrderedAdd.DependencyEdit.request`. In the grouped checker `e.apply` describes all ordered dependency names and `e.tagged` describes the interleaved nine-tag references. A different expected string array cannot be supplied. Flags still determine the auxiliary version checks. Direct removal constructs one removal edit. Cached stored addition constructs an add/remove edit for its tagged observer while retaining its separate counted-wire and cache checks.

[TaggedLaws.lean](TaggedLaws.lean) proves that projecting DT_NEEDED after the tagged action agrees with editing the original projection. It also equates the complete tagged array with the preceding exact add/remove/rename expression for arbitrary original operands. The proof covers repeated keys, first-NUL normalization of additions and ordered surviving rows. Actual bare and tagged readers can select different original tables or reject at different points. Both execute at their existing points in the program.

The [ordinary checker equations](canonical/PublicAction.lean) compare the complete direct-removal and cached-addition helper results on arbitrary input bytes with their actual fb64950e definitions. The grouped equation uses exactly the edit computed at the ordinary command. All three equalities include errors. Each old body is extracted from its pinned Git source during replay. These equations compare the requested checks and the two named realizations. Separate source-qualified and normal-command evidence is needed for the candidate that the chooser ultimately publishes.

The [compatibility alternative](compatibility/PublicAction.lean), 6d2e8be9, retained the old two-argument behavior even for an artificial mismatch, by allowing a separate tagged action. At the actual normal call it passed the edit and its tagged projection explicitly. On the untouched protected-object fixture, supplying flags that remove libfoo.so together with an identity edit makes the old arrangement reject the unchanged file at its tagged comparison. The one-edit helper accepts it. The ordinary constructor couples the flags and edit, and both candidates reject the unchanged file at the dependency-name check. [Compatibility readback](compatibility/mismatch.log) · [One-edit readback](canonical/mismatch.log)

| Product/source inventory | Plain merge b69+fb649 | Compatibility 6d | One-edit 912 |
|---|---:|---:|---:|
| 146 normal caller modules, physical/nonblank | 34,176 / 30,622 | 34,180 / 30,625 | 34,177 / 30,622 |
| 144 reachable Patchelf modules (two external CLI modules excluded) | 32,398 / 29,018 | 32,402 / 29,021 | 32,399 / 29,018 |
| 162 tracked Lean files, including tests | 37,088 / 33,266 | 37,092 / 33,269 | 37,089 / 33,266 |

The merged tree is `f1039b346e7dff44c56330d726b9a68b2e28d061`. The one-edit product adds one physical line and zero nonblank lines over that tree. Relative to cee, the entire integrated candidate grows by 69 physical lines. Those lines include the common-index policy and the new cache candidate. Only the tagged lift cost applies to this comparison.

The compatibility graph rebuilt five of the 146 actual source-bound modules, including the new OrderedAdd definition and its two relevant clients. The last change rebuilt Flags and Main only. Every inherited source and all four original compiled facets were verified on import. The bound catalogues include 343 direct import edges. Both theorem closures passed leanchecker, strict warnings and the default 200,000-heartbeat limit. No normal native binary was built for this comparison. [Intermediate source catalogue](compatibility/product.gz) · [One-edit source catalogue](canonical/product.gz)

To reproduce, supply the authenticated b69 146-module tier and its catalogue from the [common-index workload comparison](../common-indices/workload/README.md). The driver builds each affected reverse, extracts the historical bodies, compiles and kernel-checks the proofs, and executes both diagnostics:

```sh
python3 replay.py --repo GIT --b69 B69_TIER --sdk LEAN_4_29_1_BIN \
  --parent-inventory ../common-indices/workload/suffix-bindings.gz
```
