# Retained application interval versus raw reference absence

A successful `Apps.observe` returns samples from each file's own elected physical origins. If any one returned interval contains a registered 32-byte key as an infix, preserving that observation forces `NixReference.query` on the complete destination file to be true. Global absence of that key is therefore impossible under the same request. The theorem does not presume fixed source/destination file offsets or any particular writer.

`AppIntervalContents.member_infix` factors the acquisition inversion from the earlier [exact-value proof](../packaging-publication-choice/AppReference.lean). `observed_hash`, `retained_hash` and `no_absent` use the existing `ReferenceCover.query_iff_infix` and `LiveNameInfix.extract_infix`; no matcher is introduced. `ExactAppCase` derives the earlier exact-value membership case from the shared inversion. The historical `PackageWatch.scan` version follows by its existing `scan_eq`.

The old complete `PackageWatch` module cannot be imported unchanged on this product: its `policy` expects the earlier function-shaped `SetObservation`, whereas the current API changed. That failed attempt is preserved. No incompatible old artifact was overlaid. The historical module remains immutable evidence; it is not newly retired by this packet. The new module name avoids colliding with historical `AppReference`.

## Actual consumer

`Apps.obstruction` reads only the original application intervals and returns an optional proof that **every** destination preserving that observation must retain the raw key. It does not scan a constructed destination. `WatchedPublication.feasibleDeactivate` consumes it before the existing actual cache/path `deactivate` computation and refuses an impossible retained-interval/obsolete-absence conjunction with a semantic diagnostic.

`noEffects` proves no existing complete typed `Effects` value can satisfy that conjunction. `successful_unchanged` proves that every old `deactivate` success for a 32-byte old key is admitted by the wrapper with exactly the same returned result. This is useful refusal and preservation of the earlier successful domain, not a new construction or a complete feasibility solver.

The parent is frozen `f29164e6f1eb90c2839973f74cca5395137c843d`, typed-publication on actual product `acf1bb01f2c63c83b0349e704abdaf179de3f13c`. Its complete 155-module source/binding packet is reused. This additive proof performs no product edit or native build.

## Source-rooted discriminator

The parent packet's `original.so.gz` expands to `exact-runtime.watch`, SHA256 `c724a1194d8979fddfa730bccfe7bbef0ed96b5746d6d4cb3b2594f37a91c321`. The obsolete Q key is `wm71mgcaygrmf7nh2fhxysdr5d8nd0m3`, at file offset 131121, virtual address 196657, inside the cache descriptor. Five page worlds are actually elected.

| Requested interval(s), VA/width | Individual interval contains Q | Source obstruction | Original cache plan |
| --- | --- | --- | --- |
| 196616/4 (word only) | No | None | Accepts |
| 196657/32 | Yes | Proved | Refuses overlapping write |
| 196656/34, Q strictly inside | Yes | Proved | Refuses overlapping write |
| 196657/16 and 196673/16 | No | None | Refuses overlapping write |
| Empty request | No | None | Refuses missing explicit watch |

The complete source query is true in all five controls. The actual new optional caller succeeds on the four-byte request and refuses the full-hash request before construction. No physical-file equality is inferred from a mere memory-only observation: this reader must successfully acquire its actual sampled file intervals. The witness is existential over real samples; absent worlds, empty samples and failed reads cannot establish it. The split-half control deliberately does not concatenate samples from different intervals/worlds. Its lack of this sufficient obstruction does not imply feasible cleanup.

## Cost and replay

The consumed optional caller adds two source modules, 97 physical/87 nonblank lines: `AppIntervalContents` 44 and `RefuseRetained` 53. Complete actual compiler cone: 153 modules, 36,340 physical/32,754 nonblank; parent `WatchedResult` is 151/36,243/32,667. The exact-value corollary adds nine lines separately (154/36,349/32,763). Diagnostic CLI is 25 lines. No old production or historical proof module is retired; this is a stricter explanatory preflight, not a concision claim. `bindings.json.gz` includes all selected parent bindings plus the three new modules, and `audit.log` verifies the actual imported artifacts against the frozen parent.

Reconstruct the parent using its portable packet, then run:

```
python3 replay.py --sdk SDK --imports PARENT_IMPORTS --stage EMPTY \
  --source ORIGINAL_WATCH --request request.txt
```

All three new modules compile strictly on Lean 4.29.1 with standard axioms. The optional arguments run the five source controls and both actual optional-caller outcomes. Raw ELF membership is the stated contract. Connection to NAR scanning additionally needs the separately proved regular-file framing assumptions; symlinks, directories and arbitrary scanner preimages are outside this theorem.
