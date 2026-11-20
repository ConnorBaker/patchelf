# Independent version-owner repair controls

This supplements the pre-fix [ordinary packaging counterexample](../README.md).
It preserves that original observation. It changes no runtime or existing tests.

Candidate source `f185e09c6c9fe9b38c11fc754bbcffb51d90cd84`, owner-frozen
executable SHA256 `128fcafcbd21c3307b7ec577a69264238dea50b14470474e3e723791a52f0fa6`.
Baseline is accepted production `3b5f6f9a8e90e8e9bf6d3dba2d345f8d0210ab2f`,
SHA256 `af8d54db24e33f31064078b4b36f68bcbe9c8b1cef63783164294e8c9813e75b`.
Official pinned2b oracle SHA256
`2e9661649bcdbef36a4e8dd664848a87467a4fbf20d58f26a9d41fc9465960a9`.
This reviewer independently read actual source and ran finite controls; this
receipt does **not** establish a source-reverse build, theorem or whole-suite acceptance.

The normal shared library is linked with V1 and V2 inheriting V1: four auxiliary
name references, including the parent. Seven modified sources independently
exercise a real V1 name equal to the path; a V1 name equal to its suffix `lib`;
runtime VERDEF address mismatch; runtime count mismatch; malformed auxiliary
link; malformed definition link; unknown physical DYNAMIC tag after the first
DT_NULL. The last five are conservative-fallback controls, not valid ABI claims.

Each source receives short `/other`, a long `/relocated/` plus100 literal `L`
bytes, shrink, and removal requests. Exact argv and outputs are recorded by
replay. All32 paired source digests agree across baseline, official and candidate;
all inputs remain unchanged. Independent readelf dynamic readback verifies the
requested path in every output, including malformed version-chain controls.

Generated [comparison](qualified-independent-checks.json): **32 passed, zero failed**.
Normal short/long/shrink remove the obsolete full store literal and its exact
32-byte hash fragment; removal retains them. All four preserve all actual
version names and dlopen/exported returns42. Real aliases preserve their full
version names and old hash. Mismatched/malformed/post-NULL-unknown cases retain
the old hash conservatively. Only the four ordinary candidate outputs are
native-loaded. The alias/malformed controls use actual byte consumer readback;
no native validity or loader safety claim is made for those altered inputs.

Native C++ destroys the real version alias on editing because of its known
version-reference identity bug. Native equality is therefore deliberately **not**
the expected alias behavior. NEEDED replacement likewise has its own specified
suffix/string reuse behavior; this repair adds no global old-name erasure rule.

Source inspection: new SourceDefinitions(input) records an actual successful
source observation; it is not supplied arbitrary context. The class observer
corroborates unique runtime DYNAMIC, DYNAMIC section, actual pool, numeric link,
VERDEF owner/count and both bounded chains. Newly enabled class and typed
writers check the realized target's version rows/names before returning it;
failure returns to the existing conservative behavior. This runtime validation
has not acquired a new source-useful acceptance theorem.

Replay from this extracted directory (fresh label, explicit compiler/binary):

```sh
python3 replay.py --cc /path/to/cc --binary /path/to/candidate --label independent-candidate --expect-repair
```

Requires native ELF loading and readelf on PATH. The script emits every source
and separate target plus exact commands/hashes and raw observations. The explicit `--expect-repair` switch asserts the intended candidate
expectations above; without it the script records observations. Frozen
comparison JSON records the independently asserted paired run. No timing
inference or changed production selection follows from this receipt.
