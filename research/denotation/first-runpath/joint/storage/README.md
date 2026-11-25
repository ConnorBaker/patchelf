# What bytes does the shifted finalization array supply?

For the candidate’s fixed-address ELF64 little-endian placement, call the first old array byte’s new file offset `p`. It is the original offset plus the difference between the start of the appended backing and the original LOAD page start. Given eight reserved bytes before the old array, an in-bounds original array and a representable original DT_FINI value, the ordinary byte writer places that value at `[p−8,p)`. Every byte in `[p,p+length)` equals its original array byte. Starting the array eight virtual bytes earlier puts old element `i` at its original virtual address as element `i+1`. [Theorem and original-data hypotheses](Storage.lean)

The hypotheses distinguish the two parts of the ordered write list. Before the designated pointer assignment, other writes must avoid the old array. After it, they must avoid both the pointer and old array. These are sufficient conditions. A later identical write could also preserve the word. The proof uses the existing editor’s frame and size laws, fixed-width write decomposition, Lean’s byte-array slice laws and the executable header-word reader. [Frame](../../../../../editor/proofs/Frame.lean) · [Size](../../../../../editor/proofs/VersionFields.lean) · [Header operations](../../../../../editor/Editor/Header.lean) · [Encoding](../../../../../editor/Editor/DynamicWire.lean)

On each original the replay obtains the unique legacy operand, original array section, copied LOAD and every write by evaluating the pinned candidate up to its emission. It checks the theorem’s extent hypotheses before emitting. The standalone native runs the public SET and its publication checks. Its complete output matches that emission. An independent ELF reader follows DT_FINI_ARRAY on each emitted file, reads every word and repeats the read at the old virtual address. Inserting a conflicting assignment immediately before the original pointer assignment preserved all emitted bytes. Moving that conflict immediately after it changed the decoded callback to the original value plus one. [Replay](check.py) · [Original construction](../FirstRunpath.lean)

| Linked original | Words before prepend | Writes before pointer | Writes after pointer, initial / aligned candidates |
| --- | ---: | ---: | ---: |
| Upstream version-definition executable | 1 | 11 | 16 / 19 |
| Callback priority 202 | 3 | 12 | 16 / 19 |
| Callback priority 404 | 3 | 12 | 16 / 19 |

The two priority cases have the same original DT_FINI value and the same set of array words. Their first two words occur in opposite orders. Both candidates preserve that distinction. All three pairs of native outputs were byte-identical despite the three additional planned writes. [Initial native and file digests](replay.json) · [Aligned native and file digests](aligned.json)

The file equation supplies the initial values for the existing `Finalizers.prepend` law. Its cells are reads performed at invocation time. If each corresponding old cell read and the new first cell continue to return their corresponding targets, prepending the latter runs the old reverse-order sequence and then the legacy call. The storage theorem alone gives no lifetime guarantee when a callback modifies memory, supplies no page-election law, and does not establish successful public SET for every original meeting the listed storage conditions. The mapping and process results are separate finite observations. [Existing sequencing law and mutable-read counterexample](../../finalizers/Finalizers.lean) · [Fresh page elections](../Mapping.lean) · [Actual callback invocations](../callbacks/check.py)

With Lean 4.36.0-rc2 from the pinned SDK on PATH, run the following commands from the worktree root. The two editor build directories and pinned Batteries build must already be available. All four declarations passed the fresh kernel check with only standard axioms. The executable backing definition requires none.

```sh
scratch=$(mktemp -d)
trap 'rm -rf -- "$scratch"' EXIT
export LEAN_PATH="$scratch:$PWD/editor/proofs/.lake/build/lib/lean:$PWD/editor/.lake/build/lib/lean:$PWD/editor/proofs/.lake/packages/batteries/.lake/build/lib/lean"
(
    cd research/denotation/first-runpath/joint/storage
    lean -DwarningAsError=true -DmaxHeartbeats=200000 -o "$scratch/Storage.olean" Storage.lean &&
        leanchecker --fresh Storage
)
python3 research/denotation/first-runpath/joint/storage/check.py "$candidate"
```
