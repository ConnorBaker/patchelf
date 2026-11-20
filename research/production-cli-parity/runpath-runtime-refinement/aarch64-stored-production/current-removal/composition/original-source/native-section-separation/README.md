# Native section geometry after stored RUNPATH insertion

On production `5dfb78bf`, the original source, the requested existing string, and the verified write resources can establish both section-geometry tests of the ordinary validator on the actual emitted file. The source qualifier checks the original native header and section table, the affected tag cells through the new terminator, and the original decoded section intervals with the selected DYNAMIC extended by one 16-byte row. Both decisions use the production validator's own predicates. The proof also retains the requested path with its mode, the ordered nonpath string references, all registered dynamic-symbol names, and the existing relocation publication guard. [Joined source theorem](StoredLayout.lean) · [Existing publication result](../publication-5dfb/README.md).

The native parser includes the first DT_NULL in its decoded array. The DYNAMIC header’s declared capacity stays fixed during this stored edit. Its decoded content gains one row. Unaffected sections’ encoded lengths depend on their declared headers and the file size, including truncated raw sections. The proof frames the original native ELF header and its section-header entries, derives the native terminator position from source and planned tag words, and transfers the original intervals and the enlarged one to the actual reopened image. The additional header theorem is by the independent native-header reviewer. [Native header](NativeHeaderFrame.lean) · [Section extents](NativeExtents.lean) · [Tag window](TagWindow.lean) · [Validator transfer](NativeGeometry.lean).

The exact joined theorem now imports 53 project sources, 11,118 physical and 9,871 nonblank lines. Its predecessor imported 47, 10,763 and 9,557. The executable witness imports 54 sources and 11,174 physical lines. This costs 355 physical lines for an additional property. It retires no production or proof source. Nine changed or new proof-client modules were recompiled on the existing four-root parent with Lean 4.29.1, default resources and warnings as errors. The public endpoint uses the three standard axioms. The inherited production closure was retained. [Source and artifact pins](verification.json) · [Compiler imports](cone.json.gz).

## Actual interval boundaries

The original AArch64 apt has DYNAMIC starting at 64,480. Its effective source end is 64,992 and its stored result ends at 65,008. Placing an ordinary section beginning at 65,007 prevents the ordinary edit. Moving it one byte to 65,008 permits it. Even a zero-length PROGBITS section at 65,007 prevents publication. At 65,008 that zero-length section is admitted. A zero-length ordinary section at the first or one-past-last SHT byte is also permitted, while one positioned one byte inside the SHT fails even on the input. The production `IntervalDisjoint` checks endpoint order and exempts SHT_NULL and SHT_NOBITS. It treats an ordinary zero-length section strictly inside another interval as a conflict. All eight original files executed apt; refused operations preserved the occupied destination. [Byte generators](grid.py) · [Source, validator, flags and kernel results](intervals.json).

## A separate condition on native string references

On the same runnable apt, leave the genuine linked pool `.DYNSTR` in place and replace a debug section with an independently named `.dynstr` containing only zeros. The requested stored string `GLIBCXX_3.4.32` has index 1,540 in the genuine runtime pool. Give the named pool size 1,540 or 1,541 and leave every actual runtime input equal between the two. Both original inputs pass the joined source qualifier, native parse/validation and actual execution. This comparison sets the original dormant NULL value to 1,540 to preserve the independently retained opaque bytes. The first trial kept 1,508 and legitimately failed the source write licence; it gave no counterexample to the source theorem.

| Observed on the actual emitted files | Named pool 1,540 bytes | Named pool 1,541 bytes |
|---|---|---|
| Pure stored target and native validation | parse fails with `dynamicOffsetOutOfBounds` | passes |
| Production normal set, kernel execution and glibc search | succeeds, apt runs with requested RUNPATH | succeeds, apt runs with requested RUNPATH |
| Ordinary target equals pure stored target | different bytes | identical bytes |
| Actual registered reader on normal publication | fails, PT_DYNAMIC size 592 and SHT_DYNAMIC size 528 | succeeds, equal 592-byte declarations, all 55 declared names retained |
| Lean ordinary print on normal publication | fails, inconsistent dynamic string-table link | same failure |
| Upstream C++ print and GNU readelf on normal Lean publication | requested path | empty text |
| Upstream C++ set and print on its own publication | both succeed, requested path | both succeed, requested path |
| Native execution of the C++ publication | glibc exits 127, unresolved symbol | same failure |

All normal outputs contain a DT_RUNPATH. For the Lean publications both the runtime mapped DT_STRTAB bytes and glibc's search trace give the requested path. On the 1,540-byte file the fallback publishes different section capacity; the active section and program stop at the same DT_NULL. The registered reader requires equal declared spans. On the 1,541-byte file the native parser accepts an in-bounds new index despite an empty string in the unrelated named pool. This file disproves the necessity of identical named and runtime pools for the registered effect. On its own output C++ reports success and returns the requested path, yet both executables fail during guest symbol resolution. [Joined-source and native-parser readings](decoys.json) · [Independent header/LOAD election, two CLI printers, GNU readelf, declared reader and glibc](oracles.json) · [Matched measurement](oracle.py).

The original contract applies the same registered reader to both files. It requires a singleton requested RUNPATH, retained ordered nonpath references and retained declared symbol names. It does not contain the ordinary CLI printer. The 1,540-byte fallback refutes that exact contract for unrestricted ordinary publication under the present source qualification. The 1,541-byte source meets the registered contract on the actual ordinary output, while its surface printer still fails. For the stored realization, native parse needs either no named dynamic-string pool or an in-bounds reference in that pool in addition to the existing runtime-string observation. Proving the whole command also requires source-derived parse/validation and actual dispatch or an alternative realization satisfying the same reopened effect. [Registered effect](../README.md) · [Earlier distinct parser and publication controls](../publication-5dfb/README.md).

## Reproduce

Use the existing four-root and publication builds from the [parent replay](../publication-5dfb/README.md), the corresponding 5dfb78bf binary and the 2b4b49d3 C++ reference. Supply the original eight generated inputs. In each command choose a fresh output directory. The kernel execution measurements require the matching AArch64 package runtime.

```sh
python3 rebuild.py --proof "$ROLE_BUILD" --four "$FOUR_ROOT_LIBRARY" \
  --production "$PRODUCTION_LIBRARY" --lean "$LEAN" --out "$NEW_PROOFS"
export LEAN_PATH="$NEW_PROOFS:$FOUR_ROOT_LIBRARY:$PRODUCTION_LIBRARY:$CLI_LIBRARY"
python3 grid.py --inputs "$INPUTS" --out "$INTERVALS" --cli "$PATCHELF" \
  --lean "$LEAN" --gates TextGates.lean --witness LayoutWitness.lean
python3 grid.py --decoy --inputs "$INPUTS" --out "$DECOYS" --cli "$PATCHELF" \
  --lean "$LEAN" --gates TextGates.lean --witness LayoutWitness.lean
python3 oracle.py --cases "$DECOYS" --out "$ORACLES" --cli "$PATCHELF" \
  --cpp "$UPSTREAM" --lean "$LEAN" --comparison PublicComparison.lean
```

On joint candidate 224fda7e the integrator applied the identical ordinary command three consecutive times to each of these sources and to unmodified apt. The 1,541-byte case publishes the requested path on the first call. The second publishes `LIBCXX_3.4.32` and loads the system provider again. The third preserves that erroneous result. The 1,540-byte and package controls preserve the first publication byte for byte on both subsequent calls. These observations follow PT_DYNAMIC, DT_STRTAB and the containing PT_LOAD independently of section names. [Original and emitted hashes, bounded path and provider](repeat-224.json).
