# Adjacent virtual half-watches can preserve a hash without retaining its file occurrence

The complete existing `Apps.observe` result for two adjacent 16-byte virtual intervals is equal on the two generated real ELF files, in all five elected page worlds (4, 8, 16, 32 and 64 KiB). The existing `NixReference.query` returns **true on the source and false on the target**. Both files pass the actual `parse` returning its `IsValid` certificate. The existing glibc loader and driver execute both with exit zero and answer `1671982262`.

This is a finite, reproducible counterexample to combining separately file-backed half-watches into one retained contiguous raw occurrence. It is not a counterexample for two halves strictly inside a common page, and does not establish a general ELF transformation or Nix-store equivalence.

## Actual readers and consumed preflight

`Compare.lean` invokes the existing `Apps.observe`, `Apps.origins`, `Apps.obstruction`, actual ELF `parse`, and the existing fixed-32-byte raw query. It asserts complete observation equality, all five worlds, original presence, final absence and both parse successes. No matcher or shadow observation was added.

The requested virtual intervals are `(67108848,16)` and `(67108864,16)`. The boundary is 64 MiB, divisible by every elected page size. All source worlds elect physical starts `458736,458752`; all destination worlds elect `458736,589824`. Thus the target preserves each read while separating their file origins. Each file independently elects its own PHT, LOADs, worlds and origins.

The **existing source-only** preflight returns no obstruction for the two halves. It returns a proved obstruction for the one 32-byte source interval at the same start; the target's whole-interval read fails because it has separated backing. This exercises a distinct capability of the existing preflight rather than adding another weaker predicate or another scan. The preflight's `none` is only an absence of this sufficient obstruction, not a promise that its path/cache writer can construct the alternative.

These are positive-length, nonempty five-world observations. `Apps` uses contiguous, bounded file origins; this example does not substitute a memory-only or zero-fill read, nor obtain equality from an empty world list.

## Real fixture construction and limits

The original seed is the earlier c724 regular ELF, SHA256 `c724a1194d8979fddfa730bccfe7bbef0ed96b5746d6d4cb3b2594f37a91c321`, archived as `original.so.gz`. `generate.py` retains all original LOADs, relocates the expanded PHT into mapped free padding, and adds a high-VA read-only mapping containing a copy of the cache note. It clears the old copy of Q, so source Q occurs exactly once. The target splits the added mapping at the common page boundary and moves the second part to a file span separated by a 128 KiB gap. The note/header and other observations beyond these watches are not claimed retained. This is not output of the current path/cache writer.

The native control invokes the already built proposed glibc loader with the existing driver; no native object or production suite was built here. Raw membership concerns complete ELF bytes. The separate regular-file NAR framing bridge has its own explicit hypotheses; no new claim about arbitrary NAR entries, symlinks or reference-scanner preimages follows from this replay.

## The unaligned original pair

`FixedPageCover.lean` strictly proves, for arbitrary program fields and each supported page size, that a `loadPages` file window overlapping either original half at VA196657/196673 covers their entire union. This derives from actual rounding, without a destination-layout premise. It is only a layer-cover theorem. A trial lift through the full ordered `pageOrigin` fold did not close; the failed sources/logs are preserved under `rejected/`. No universal same-page adjacency/impossibility theorem or stronger preflight is claimed.

## Source and cost

Parent endpoint is `f34f3fe5`, using frozen typed-publication parent `f29164e6` / product `acf1bb01`. All reused source/artifact bindings are unchanged. `bindings.json.gz` checks the actual compiled import facets against that complete consistent parent. The actual diagnostic cone is **154 modules / 36,376 physical / 32,789 nonblank**; adding the auxiliary cover finding gives **155 / 36,391 / 32,804**. Incremental Lean source is the 36-line actual diagnostic and 15-line cover theorem. Production changes: zero. The failed fold draft is unselected and receives no retirement or theorem credit.

## Replay

Use the matching Lean4.29.1 SDK and the exact parent research/product imports, rebuilt using the parent packet if necessary:

```sh
python3 replay.py --sdk SDK --imports PARENT_RESEARCH --imports PARENT_TYPED --imports PARENT_PRODUCT --stage CLEAN
```

The replay accepts paths explicitly, generates both images from the archived seed, strictly compiles the two local modules, and runs the actual reader/preflight assertions. Optional `--loader LD_SO --driver DRIVER --library-path LIBDIR` repeats the finite native control. Hashes, original native executable pins and exact origins are in `receipt.json`, `native.json`, and `generation.json`. No external namespace is overwritten.

Root regenerated both files, rebuilt the Lean probe, and reran the loader on each. The two half-reads remain equal across the five selected page sizes. Root then registered each ELF as a regular-file Nix output with both store paths included among the derivation inputs. The source output references both paths, while the split output references only the live path. The single whole-span read on the split file fails. Thus the two shorter observations can be preserved while the obsolete package dependency disappears. This pair establishes feasibility for these observations at this particular page boundary. [Actual store-reference queries and ELF hashes](root-nix.json)
