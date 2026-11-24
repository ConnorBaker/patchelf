# Predict the provider calls using SHRINK itself

Lean's existing `StateM` runs the actual search with a provider that records each pathname and its predicted Boolean answer. It prepends in constant time and reverses once. The model produces the path and the query sequence for any ordered NEEDED list, including duplicates, with or without a prefix restriction. A relative component can survive even though the search made no provider call for it. Once an absolute directory satisfies a dependency occurrence, later directories do not probe for that occurrence. [Executable model and exact-world law](Recorded.lean)

`Recorded.selected` relates three interpretations of the same operation. Given the actual provider results **in order**, it proves that the real IO returns the path computed by the Id interpreter in exactly the final world. `Recorded.target` proves that the recorded path equals that Id result. The proof composes each step of the existing `filterM` and `forIn` with their unchanged control flow. A general monad lift preserving `pure` and `bind` cannot supply the missing premise: the same static pathname can be missing, refer to a matching or incompatible library, or cause an IO error. The proof uses the pinned SDK without an additional Mathlib import. [Lean’s monad-lift interface](https://github.com/leanprover/lean4/blob/b35cb10cf2ced51a2fd1880cfdbf75c71ab7a35a/src/Init/Control/Lawful/MonadLift/Basic.lean) · [Existing first-provider law](../../../../../editor/Editor/SearchPath/FirstProvider.lean)

`Opened` describes classified provider results. An actual ENOENT from the raw-byte open discharges a false answer. An actual successful open followed at its returned world by a read of 52 bytes discharges the class/machine result when those returned bytes pass the existing header checks. These laws assume a NUL-free path. Other IO errors and malformed inputs remain outside a successful trace. [Both filesystem laws](OpenFacts.lean)

| Choice at the 5b9db941a source and its existing proof clients | Ordinary Lean | Proof-inclusive Lean | Change |
|---|---:|---:|---:|
| Existing singleton constructor and first-provider laws | 3,990 | 7,290 | — |
| Add 82-line recording law with unchanged editor and existing singleton module | 3,990 | 7,372 | +82 |
| Share the same directory loop between the generic law and the prior singleton API | 3,994 | 7,336 | +46 |

The third choice adds four ordinary lines. In the proof graph, the 87-line Recorded module replaces 45 lines of the prior NixFixup module (137 to 92), adding 42. Selection’s existing reduction needs one more definition on the same line. The Lake root list gains one name on its existing line. Both choices preserve the historical singleton guarantee. Only the third retires the old recursive implementation while keeping `NixFixup.probes` callable on an arbitrary list of directory bytes. An independent 44-line comparison proves equality to the old function for every such list and both values of its pending flag. The optional filesystem bridge costs 25 more lines. The old publication constructor still qualifies only one NEEDED and one RUNPATH; the generic trace alone cannot publish a changed three-dependency file. [Baseline counts](../ordered-release.json) · [Shared loop and actual callers](factor.patch) · [All-input comparison](Compat.lean) · [Unchanged-runtime alternative](stock.patch)

On Debian arm64 `/usr/bin/bzip2` (SHA-256 `18dc92a2280b181d2ef764dad96a9266ac1bf42a186e42f1aecb84b1bb7cb439`), both the selected `fc8e97d4` and independently built factored `779aabb4` editor made the eight predicted path opens. With an allowed prefix both made five. Each resulting file compressed and decompressed 3,072 bytes. A wrong-machine header classified false. Replacing the seventh candidate with a short header aborted the operation with status 1, left the original file intact, and prevented the final query. The package test compares the real path and every open, which distinguishes denying a directory by prefix from probing its missing files. [Actual paths and results](bzip.log) · [Package replay](packages.py) · [Recorder invocation](Bzip.lean)

To rebuild, use a disposable checkout at `5b9db941a6d32188a7b95dbade8ff3fe6a7ab21a`. Set `q` to this packet’s absolute directory, enter that checkout’s `editor` directory, and use its pinned Lean toolchain.

```sh
patch --fuzz=0 -p0 < "$q/factor.patch"
cp "$q/Recorded.lean" proofs/
lake build patchelf
./proofs/check
stage=$(mktemp -d)
trap 'rm -rf -- "$stage"' EXIT
for law in Compat OpenFacts; do
  lake -d proofs env lean -DwarningAsError=true "$q/$law.lean"
done
lake -d proofs env python3 "$q/packages.py" "$stage" "$PWD/.lake/build/bin/patchelf"
```

The independent review rebuilt the normal factored executable, strictly elaborated both old command client statements, and ran `leanchecker --fresh` on their joined graph with the general, legacy-compatibility and filesystem laws. The stock-only recording module is recovered by applying `stock.patch` to a copy of Recorded.lean and importing the unmodified product. The package experiment requires the named Debian program, readelf and strace.
