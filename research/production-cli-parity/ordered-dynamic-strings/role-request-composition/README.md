# Same-request path SET and rename composition

Pinned selected product: `cf186a435416ab49a213ca78c4db4dac9cc227de`.

The compiled, kernel-checked endpoint is:

```lean
RoleRequest.set_then_rename
  (first : RoleRequest src middle req [] enrolled)
  (second : RoleRequest middle dst req names enrolled) :
  RoleRequest src dst req names enrolled
```

It composes two **independently reread actual** role contracts. Both read the same middle file with the same enrolled selector, so their successful results agree deterministically. The original and final elections remain independent and ordered. No equality of origins or layouts, no i386-only premise and no supplied target guard is added. The helper proves `(old.request req []).request req names = old.request req names` for every `Option` request, including removal, every name replacement list and every role value.

The real final publication guard follows immediately by the already-shipped theorem: `(first.set_then_rename second).checked`. Thus the mixed ordinary i386 proof can combine its path-only result and its already-same SET+rename result without another whole-reader proof. This lemma alone does **not** derive either stage's source applicability or claim standalone command success; the integrating owner consumes their actual separately established role contracts.

Existing `setPathRefs_comp` is deliberately not reused as the theorem: it maps existing rows and preserves multiplicity, whereas the selected `PathRoleValue.setPath` collapses multiple paths and can create a path. Existing optional `Parametric.request_eq` proves an implementation equality, not this composition. No duplicate full RoleRequest composition was found in the selected source/research search.

All 63 combinations of three role states (absent, present, duplicate paths), seven requests (None, RPATH/RUNPATH × empty/nonempty/counted-NUL text) and three rename lists pass. Direct absent-empty remains absent, present-empty is one empty path, duplicates become one path. The formal theorem covers all values; these controls exercise its intended boundary.

Four tempting generalizations are false and the executable controls confirm each: (1) first create a nonempty path, then apply empty SET to an originally absent role; (2) first remove a present path, then empty SET; (3) first supply counted nonempty bytes `[0,120]`, then truly empty SET—visible C strings agree but absent/present-empty differs; (4) rename `a→b` in the first leg and `b→c` in the second while pretending only the latter rename occurred. Therefore exact same request and the path-only first rename list must not be silently weakened. The common enrolled selector is what makes the independently reread middle comparable.

`Compose.lean` is 33 physical lines including two axiom reports. The existing selected parent is 8 project modules/2,587 physical/2,290 nonblank/7 project edges; the theorem cone is9/2,620/8. Tests and portable replay are separately charged in receipt.json. Product source/runtime/native changes are zero; no product rebuild occurred. The product sources of the complete 8-module parent matched selected Git exactly, and all available public/private/server/IR facets were SHA-bound. The new theorems use only `propext` and `Quot.sound`.

The self-clean portable replay was actually run: source+artifact checks, strict compile, leanchecker and all controls pass. It accepts an existing exact parent tier via `--lib` and pinned SDK `--sdk-bin`; it recompiles only the small upper proof/control leaves. Initial harness mistakes (missing --root and missing SDK lean on PATH) are recorded in the receipt rather than represented as proof failures. Recipient version_binding_public copied frozen Compose source/artifact by value. All original scratch and donor leases were released after sealing.
