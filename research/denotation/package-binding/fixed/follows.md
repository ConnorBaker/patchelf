# The edited requester as the next client’s provider

The first DSO is loaded by pathname with `RTLD_LOCAL | RTLD_NOW`. It calls `api@V1` and supplies an unversioned function to a later DSO that needs `versions.so`. A distinct disk file of that name is present under the later requester’s RUNPATH in every case. The observed function returns 35 from the resident object and 91 from disk. [Fixture and both process loads](follows.py)

| Offered name on the first DSO | Input files | Object satisfying the later NEEDED | Later call |
| --- | --- | --- | ---: |
| `versions.so` after ordinary dependency replacement and SET | Original section tables | Resident | 35 |
| `revision.so` after ordinary SET-SONAME | Original section tables | Disk | 91 |
| `versions.so` | GNU stripped both section directories | Resident | 35 |
| `revision.so` | GNU stripped both section directories | Disk | 91 |
| `revision.so`, then `versions.so` | Two active SONAME tags | Resident | 35 |
| `versions.so`, then `revision.so` | Two active SONAME tags | Disk | 91 |
| Out-of-pool first operand, then `versions.so` | Two active SONAME tags | Resident | 35 |
| Absent | Sole SONAME removed | Disk | 91 |

The same mapped DYNAMIC table and string pool supply the offer and demanded package in a single pass. The first DSO’s original GOT destination 198352 still selects `api@V1` at provider-relative offset 66660. Its own two calls return 35 and 3 in every row. The later requester reads NEEDED and RUNPATH from its own mapped table, including when it has no section directory. Its unversioned call is checked in the process by both returned value and the dependency’s device/inode identity through `dladdr`. The Lean consumer predicts object selection; the process also checks the actual function result. [Shared mapped readers](../ElfInput.lean) · [Two-requester interpretation](Consumer.lean) · [Ordered acquisition](../../../dynamic-path-window/insertion/placement/comparison/runtime-newtext/primary/sources/FiniteNeed.lean)

glibc stores the last dynamic entry seen for tag 14 before DT_NULL. When a previously loaded pathname does not match the new request, it compares that entry’s string in the object’s active DT_STRTAB and can acquire the name. The Lean offer reader therefore reads only that operand. Both readers require the mapped table and bounded string pool on the supported AArch64/4 KiB profile. The original section-based editor SONAME query still returns `unsupported ELF table` on both stripped first DSOs. [glibc’s tag traversal](https://github.com/bminor/glibc/blob/glibc-2.39/elf/get-dynamic-info.h#L39-L63) · [glibc’s existing-object match](https://github.com/bminor/glibc/blob/glibc-2.39/elf/dl-load.c#L1824-L1848) · [Ordinary editor query](../../../../editor/Editor/Dynamic.lean)

The mapped reader grew from 92 to 118 lines; the two-DSO consumer shrank from 25 to 21. Lean checks `read` and `readSlots` against their actual `cea61fd95` bodies for arbitrary byte arrays and watch lists by definitional equality, including every earlier error. The [eleven-context receipt](../agreement.json) was regenerated independently. It differs only in the two entries that identify the reader source hash. The former receipt is available at `a31a83df0:research/denotation/package-binding/agreement.json`. The [reader-split comparison](../reader-split/README.md) still archives its 92-line comparator and the selected ordinary editor. The [fixed-index V1/V2 native replay](comparison.json) reproduced its full earlier JSON with the new reader.

Run `python3 -B research/denotation/package-binding/fixed/follows.py` on the AArch64 package host. It builds the proof and eight process comparisons in a temporary directory using the selected ordinary editor at `4533b4dbc`, the pinned LLD, and the existing cold package-reader build. The selected StringPool dependency reports its existing deprecation warning. The added consumer and byte-reader equivalences compile with warnings as errors.
