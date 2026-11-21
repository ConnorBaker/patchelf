# Complete setter success compatibility: c6c9 to 678

`prior_success` proves for arbitrary input bytes, request bytes, force flag,
interpreter request, page and keep-old flag: if the complete c6c9 setter returns
`.ok out`, the complete 678 setter returns `.ok out` with exactly the same bytes.
There are no source/profile premises. New admissions and changed refusal diagnostics
are permitted. This is compatibility, not source-only usefulness of a new placement.

`Previous.lean` freezes only the old public caller body, references the actual
unchanged readers/allocators, and is compiled independently in both coherent source
graphs. On c6c9, `OldBinding.prior_binding` proves this function equals the actual
complete setter. On 678, `Compatibility.prior_success` proves its success inclusion
in the actual complete new setter. No old proof artifact is imported into the new
graph. Both endpoints pass Lean 4.29.1 and `leanchecker`; the new theorem uses only
`propext`, `Classical.choice`, `Quot.sound`. Generated matcher aliases are normalized
inside the binding proof; theorem statements do not mention compiler internals.

The proof keeps production readers and allocators opaque. Common binds transport
success; the old appended transaction succeeds identically through the new
first-success match. If it fails, the successor can try the MIPS allocator. Where
c6c9 selected that allocator, the new path selects the identical computation.
Neither malformed inputs nor dormant references require a new compatibility premise.

Product pins are c6c9dc6c4f3c452ec108cc8629dccb12fbd0ecbd and
67896975a823993303f750a1063d51f8bfccc455. Source and facet records cover every one
of the 53 actual transitive product modules and both independent proof graphs.
All 52 unchanged modules have identical source AND facet hashes in both graphs.
The selected ClassPathSlot sources were checked byte-for-byte against these Git pins.

Costs (physical source lines, including erased proofs): old setter cone 53/19,467;
new 53/19,471; old binding endpoint 55/19,516; new inclusion endpoint 55/19,601.
Three audit sources add 145 lines (Previous 34, OldBinding 15, Compatibility 96).
The distinct old/new audit union is 57 source versions/20,287 lines. Actual Main
remains 107 modules, 31,628 to 31,632 lines. Main plus all proof sources and both
setter source versions costs 111 source versions/32,448 lines. This adds proof
evidence; it is not a concision result or production proof-module insertion.
The replay driver and failure/provenance records are additional audit-only files.

Independent native receipts are already published at 4c80dde9dd26f4ef62631cf0193b142eb751200a,
`residual-consumers/composed-native`: exact previous/new natives, 57/57 focused
controls and all 24 matched ADD/SET pairs, complete retained readings and guests.
The previous 12 successes retain exact bytes; 12 additional cases succeed.
This task did not rebuild native code or rerun those matrices. Source placement,
relocation/alignment controls and their limits remain in the parent
`residual-consumers/backing-insertion` packet at 32eb048a45998b819da1f5b7e414a8b7c2319a04.

Replay from this directory with:

```
python3 replay.py --repository /path/to/patchelf-lean-rebased \
  --sdk-bin /path/to/lean-4.29.1-linux_aarch64/bin
```

The driver verifies pinned SDK/source hashes, reconstructs only the 53-module
transitive subset, compiles the unchanged closure once, checks unchanged transitive
sources before reusing those facets, freshly compiles both setter/proof endpoints,
and runs both kernels. Its temporary directory is removed automatically. The full
cold script was not rerun here; `--help`, all selected existing bindings, the exact
three proof sources and both kernel endpoints were checked in the existing leased
subset. No native build, whole Main rebuild or external toolchain is required.

`failed-attempts.json` preserves unsuccessful eager proof reductions and the donor
retirement incident; `recovered.json` records the exact SHA-verified restoration.
The final successful proof supersedes none of these incident records.

The independent root replay subsequently ran the portable driver from a private copy against frozen Git source. It rebuilt the 53-module common closure and both distinct endpoints on the pinned SDK. Both kernel checks exited successfully. The new inclusion proof reported five unused simp arguments and the three recorded standard axioms. The scratch tree was removed.
