# Deriving dynamic geometry after changing a resident dependency index

A versioned replacement can change two scalar words while retaining the string pool. `NeededGeometry.images` derives both the original and emitted results of the ordinary private `image` reader. Its sole changed field is the value of the selected NEEDED row. The row ordinal and operand address stay the same. Its input is an arbitrary supported ELF with an independently identified original stopped table, two original coordinates and licensed assignments. No premise evaluates the proposed output. The selected product is 4d139b33c, distributed at 1ae46bcf2 with native SHA-256 `191d75646afe37180905e5d307a669239c091969dfe9ebf450fd9cff87e4c338`. [Source conditions and theorem](Changed.lean)

* Elect the original directory, dynamic owners, unique DT_STRTAB/DT_STRSZ rows and backing LOAD. Check that both bounded scalar writes preserve the directory, pool and the original small structural-read traces. The first write can intersect the DYNAMIC table when the bytes agree. The second addresses the value field of an original NEEDED row. [Byte and directory framing](Support.lean) · [Acquisition](Geometry.lean)
* Generalize the existing FLAGS_1 value theorem to any function on the operand. FLAGS_1 supplies its original bitwise OR. Replacement supplies the new index. The real class/endian wire decoder obtains that index. The rest of the stopped prefix, including the arbitrary terminal operand, stays the same. Under a single-NEEDED premise the fresh active list is exactly a pointwise role map. [Zero-net-line generalization](word.patch) · [Scalar decoding](Rows.lean) · [Map](Map.lean)
* The optional source qualifier asks the actual role reader for the matching version file. It requires one NEEDED, one matching version filename, a different resident spelling and a common winning index representable in both fields. It uses the real incumbent/first-stored search. Distinct original indices may spell the same name. The theorem itself works at any selected ordinal with any bounded preceding write satisfying the agreements. The earlier full-file certificate tested both the proposed image and the resulting operand roster. This proof discharges its geometry obligation. Changes to the complete roster, external registered readers and real file publication require their own source arguments. [Qualifier](Original.lean) · [Earlier full-file certificate](../Case.lean)

## Package evidence

GNU bfd linked a versioned import of `PKG_1`; the new provider `libvalue.so` already occurred in the pool. The package was moved after linking. Its original NEEDED and vn_file indices both move from 53 to 60. The four successful edits produce exactly the bytes predicted from the original either bare or with both print flags. The latter print the original RUNPATH and dependency. GNU readelf sees the fresh dependency, provider filename and retained RUNPATH. Withdrawing the new provider makes the stripped library fail to load. [Independent GNU reads](../../compare.py) · [Package and glibc tests](packages.py)

| Original | File size | NEEDED value offset | vn_file offset | Provider result and watched byte |
| --- | ---: | ---: | ---: | --- |
| Ordinary | 67,712 | 65,192 | 620 | (17,127) → (43,127) |
| Independently relinked with 4 KiB maximum page | 6,272 | 3,752 | 620 | (17,127) → (43,127) |
| Stripped relinked library | 5,384 | 3,752 | 620 | (17,127) → (43,127) |
| Object reading second vn_file byte | 67,712 | 65,192 | 620 | (17,0) → (43,0) |
| Object reading first vn_file byte | 67,712 | 65,192 | 620 | Editor refuses, destination sentinel stays. Forcing the predicted bytes gives (17,53) → (43,60). |

All five satisfy the same geometric condition. The last separates correct ELF geometry from permission to publish. These fixture qualifications execute normally. The universally quantified `images` and `Window.mapNeeded` have kernel-checked proofs depending on `[propext, Classical.choice, Quot.sound]`. [Independent prediction](ReadOriginal.lean)

## Matched costs

| Retained release roots and general geometry/map laws | Ordinary Lean | Complete project Lean | With original qualifier |
| --- | ---: | ---: | ---: |
| Selected release before the two new laws | 3,872 | 5,895 | — |
| Factor the actual reader | 3,884 | 6,129 | 6,202 |
| Leave the entire ordinary reader unchanged | 3,872 | 6,182 | 6,255 |

The reusable geometry proof uses 201 lines, and its downstream one-NEEDED row map uses 21. Factoring the ordinary reader adds 12 lines. The unchanged editor uses a 64-line proof-side reconstruction of its structural queries and one line to rewrite the actual reader. Core's `LawfulMonad.mk'`, `bind_assoc` and `pure_bind` prove equality of *acquisition trees* at all table inputs, including failure and the order of reads. The actual unchanged product is the left side of this equality. The two designs differ by 53 lines at matched guarantees. The executable original qualifier adds 73. Common costs include 123 native lines, 18 runtime Lake lines and 106 proof-package lines. The nine-line runnable probe, fixture code and driver are auxiliary. [Reader split](reader.patch) · [All-input proof](query-law.inc) · [Build, evidence and verification](replay.py)

Under the selected Lean 4.36.0-rc2 SDK and AArch64 GNU toolchain, run both commands below. Supply `--editor /path/to/editor` for a separate warm selected build. The driver authenticates the runtime facets and native, rebuilds the proof clients from the distribution's Git sources, checks all 25 prior names with the new results, and removes temporary files. Both package runs use the release native. The proof of query equality connects it to the alternative decomposition.

```sh
python3 -B replay.py --unchanged --kernel
python3 -B replay.py --kernel
```
