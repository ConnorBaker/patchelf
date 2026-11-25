# Which prefix preserves the package's reads?

The AArch64 client loads a byte through a symbol fixed at its original address. Editing its search path changes the pathname that the linked executable should read. The requested edit also retains the versioned call, debugger word and original finalizer cells. These constraints apply to virtual addresses in the original package. Two symbols can read the same file byte before the edit and different file bytes after it. [Five original linked readers](../header-reader/README.md) · [Original and emitted package observations](native.json)

For the packed placement, let the prefix width be `g`, the original finalizer LOAD's file offset `o`, its length `s`, and the aligned change of file page origin `d`. The emitted file offset is `o + d − g`, the emitted length is `s + g`, and the virtual base decreases by `g`. The retained array starts where it previously did. Its extra head cell is always eight bytes earlier. A canonical subscriber to the low offset byte in these packages requires `g` to be divisible by 256 because `d` is divisible by 256. A canonical low length byte makes the same demand. This arithmetic explains the two observations. The selector contains no named field, modulus-256 rule or fixture address. [Placement code](projected.patch) · [Earlier construction](../../version-meaning/publication/README.md)

The lower bound is the least whole number of eight-byte words holding the version definitions, extended string pool and one callback. The upper bound is the original room back to the start of the source file page, the physical base, and both the file and virtual page starts for each supported page size. The selector tries the widths in order. Existing nonoverlap, symbol, alignment and dynamic-row checks qualify proposals. For each surviving proposal it reads program headers and original enrolled addresses through the proposed bytes in all original page-size worlds. It materializes the first proposal with agreeing reads. The ordinary file publisher then checks the actual output's mappings, names and path. The order establishes the smallest gap satisfying those source and mapped-read checks. A later publication failure can still reject the command. [Selector](projected.patch) · [Source and actual mapped-value reader](../observed-writes/candidate.patch)

| Source and request | Widths tried | Width selected | What the running client read |
| --- | ---: | ---: | --- |
| Canonical LOAD offset byte | 7 | 512 | 208 |
| Canonical LOAD file-length byte | 7 | 512 | 200 |
| Neighboring high byte | 1 | 464 | 0 |
| Rounded alias of the first offset byte | 1 | 464 | 208 from the moved page copy |
| LOAD byte and an inert neighbor | 7 | 512 | 80 and 0 |
| Inert neighbor and previous version-definition operand byte | 22 | 632 | 0 and 216 |
| Both preceding constraints together | 241 | None | 80 and 216 on original, destination sentinel survives |
| Canonical offset, 2,050-byte request | 1 | 2,304 | 208 |
| Canonical offset, 2,230-byte request | 4 | None | 208 on original, destination sentinel survives |

Both independent two-reader edits work in the same linked layout. One requires `g ≡ 0 (mod 256)`, the other `g ≡ 120 (mod 256)`, so the joint file has no eligible packed placement. On the longer single-reader request the source admits widths 2,488 through 2,512. The next width that preserves its enrolled byte is 2,560. On every successful output a compiled-root probe saw the complete requested path, the process resolved and called `exported_api@MYAPP_1.0` for 42, and glibc populated the original debugger slot. The active finalizers were the old legacy function followed in storage by the identical original cells at their original addresses. The separate runtime proof describes when this gives the same late dispatch. [C client](pair.c) · [All 11 cases](native.json) · [Independent shutdown law](../../version-meaning/publication/callback-effect/README.md)

## Does searching require making hundreds of ELF files?

The search constructs a view of original bytes, zero padding, the copied source page and the candidate's ordered writes. It uses the existing `View.cut`, `View.join` and `View.write` from the file-window proofs. The comparison variant uses the same loop, source qualification, enrolled values and final verification. It changes the view to an actual file rendered for each surviving width. Separate counter builds and uninstrumented timing builds have frozen digests. [Variants](variants.py) · [Counters and individual timings](cost.json)

| Input | Geometry tries | Projected PHT reads | Full anchored images with projection / rendering | Logical bytes in full images with rendering |
| --- | ---: | ---: | ---: | ---: |
| Canonical | 7 | 7 | 1 / 8 | 548,032 |
| Alias | 1 | 1 | 1 / 2 | 137,008 |
| Incompatible pair | 241 | 7 | 0 / 7 | 478,632 |
| Insufficient room for matching low byte | 4 | 4 | 0 / 4 | 274,016 |
| Second offset byte, four extra MiB at EOF | 257 | 257 | 0 / 257 | 1,095,541,656 |

On the padded refusal, the projected reader requested 175,017 logical bytes and its backing source windows supplied 160,625, including the original retained reads. Both counters include repeated reads. Complete CLI median time over five interleaved runs was 61.2 ms projected and 90.7 ms rendered. For the ordinary alias the medians were 5.35 and 5.30 ms. The byte counts concern the selector's logical work and the complete images it constructs. They do not count allocator metadata, intermediate buffer allocations, or work by earlier CLI phases. The actual PHT is re-elected once per surviving resource in the projected view. [Counters, commands and checked destinations](measure.py)

The bounded choice adds 22 ordinary Lean lines relative to the mapped-value guard and moves ten existing lines out of the proof module, for twelve additional physical lines across the maintained sources. A separate research theorem identifies the projected plan with the complete emitted file on all resources and all read windows. It costs 21 Lean lines and 916 bytes beyond the product. The release integrates and measures its public proof separately. These experiments cover the packed placement and the registered address ranges. The independent Lean kernel checker passed this theorem on both the bounded executable and the merged bounded-and-split executable. [Both subject hashes and proof facets](proof.json) · [All-window equality](ProjectedFile.lean) · [Exact source patch](projected.patch) · [Joint release check](../release/check.py)

To rebuild all four executables and replay the native cases and deterministic counters, run `python3 -B rebuild.py` on the pinned AArch64 host. To check just the ordinary executable, run `python3 -B replay.py /path/to/patchelf`. The native probes use the original linker and installation environment and a disposable directory. To elaborate the all-window theorem against a built release, run `lake env lean -DwarningAsError=true /absolute/path/to/ProjectedFile.lean` from that release's editor/proofs directory after building its Window target. [Rebuild](rebuild.py) · [Fixture and package replay](replay.py)
