# Which LOAD extension can a shared-library loader reserve and release?

On an AArch64 library with a versioned dependency, the first 3,128-byte RUNPATH fits in the original 4 KiB mapping. Adding one character sends the selected command at `39c32eaf3` to an EOF placement. It prints the requested name and glibc 2.39 refuses to load the result. Every LOAD still has congruent file and virtual addresses. The linked library, an alternative that runs, the original-address subscriber and both following dependency replacements are reproducible. [Versioned package](pool-binding.py) · [Inter-LOAD placement and object](pool-gap.py)

For page size `q`, glibc rounds each LOAD's virtual start down and the end of its file mapping up. If any adjacent rounded mappings fail to abut, it requires the last start to be at or beyond the first end before protecting the intervening range. The reservation extends from the first start through the last LOAD's memory extent. Each subsequent LOAD can install a fixed mapping. On unloading the object, glibc unmaps that original reservation. The source's LOADs have nondecreasing start addresses. Thus any segment reaching beyond the rounded end of that reservation covers a suffix beginning there. In page units the suffix is `[ceil(lastEnd/q), max(ceil(eachEnd/q)))`, with memory ends for these two bounds. This interpretation assumes representable addresses and completed mappings. The close observation applies when the loader actually releases the object. Other loader checks, retained handles and available address space affect the process result. [LOAD command and adjacency](https://github.com/bminor/glibc/blob/glibc-2.39/elf/dl-load.c#L1124-L1158) · [Reservation length](https://github.com/bminor/glibc/blob/glibc-2.39/elf/dl-load.c#L1244-L1261) · [Protection and later mappings](https://github.com/bminor/glibc/blob/glibc-2.39/elf/dl-map-segments.h#L100-L150) · [Release](https://github.com/bminor/glibc/blob/glibc-2.39/elf/dl-unmap-segments.h#L24-L33)

The ordinary candidate now preserves each originally successful protection-bound check and each page originally outside the residual suffix. In every originally congruent world the proposed residual interval must fit inside the original one. This permits a library with existing out-of-reservation mappings to keep running with the same residual pages. The implementation uses the existing `Area.covers`, `List.foldl` with `max`, and `Option.all` and `Option.any` to express the conditional reading. It computes both readings from the original and proposed program headers before publishing. The checked `Plan.published_mapper` transports this condition to a fresh election of the program headers on the emitted file. `ExtendedLoad.Offer.retains_owner`, the original reader enrollment and first-path publication obligations continue to apply. [Complete candidate](pool-mapper.patch) · [Original page owner law](../../../../theory/ElfTheory/ExtendedLoad.lean) · [Ordinary file theorem](../../../../theory/ElfTheory/FirstPathPublication.lean)

The DSO role uses original ET_DYN and the last active `DT_FLAGS_1`. Glibc refuses an object marked `DF_1_PIE` in the ordinary shared-library role. The kernel can launch that same image as a main program. A compiler-linked marked PIE called its provider and exited 31 before and after the long edit. PT_INTERP alone does not identify that role. The formula includes every PT_LOAD in the congruence and adjacency tests, including empty program entries, for the five page sizes already offered by the editor. An explicit invocation of the dynamic linker as the main executable uses a different admission mode. [Dynamic flag selection](https://github.com/bminor/glibc/blob/glibc-2.39/elf/get-dynamic-info.h#L42-L69) · [PIE admission](https://github.com/bminor/glibc/blob/glibc-2.39/elf/dl-load.c#L1268-L1287) · [Kernel main](https://github.com/torvalds/linux/blob/v6.12/fs/binfmt_elf.c#L976-L1006) · [Linked PIE replay](pool-mapper.py)

The following results use Ubuntu AArch64 glibc 2.39-0ubuntu8.9 with 4 KiB native pages. The remaining page sizes are evaluations of the Lean reader.

| Original and request | Normal result and fresh observation |
| --- | --- |
| Ordinary two-LOAD DSO, 4,335 bytes | The invalid first-LOAD extension is declined. This EOF-only constructor has no legal offer on that source. Both the upstream editor and an in-file representative run. |
| Same DSO with a third read-only LOAD, 4,335 bytes | The earlier first-LOAD answer fails. The revised ordinary search reaches the later LOAD. The versioned call and the unaffected alias return 31 and 46, and the DSO leaves no mapped pages after close. |
| A middle LOAD exceeds the original reservation | Grouping both source observations behind a single implication masks the original pass of the protection-bound check. That ordinary command publishes an unloadable file. The independent observations preserve the original pass. |
| Middle LOAD already extends past the reservation, 4,335 bytes | The intermediate command compares only two boolean results. It publishes a DSO returning 31 and 46. The original leaves pages 33 and 34 after close, and its output leaves pages 33 through 38. The quantitative condition declines that placement. |
| Neighbor originally extends into page 36, 3,129 bytes | The normal setter publishes a working library. Pages 33 through 36 remain after close in both original and output. |

On the later read-only LOAD output, the following pinned upstream dependency replacement selected the versioned `box` provider and returned 79 while the alias still returned 46. The selected Lean replacement declined that same input. Pass `--reference` to the replay to repeat both next commands. [Original public replacement and upstream comparison](pool-binding.py) · [Later LOAD continuation](pool-mapper.py)

The close test locates the actual image through an exported function and `dladdr`, closes its one handle, then matches file device and inode in `/proc/self/maps`. The unchanged original data and the five preparations are regenerated by the replay. The source property promises an inclusive bound on new residual pages. It does not specify the contents clients may read after unloading, or make a universal claim about users of the appended storage. [Process and original-file checks](pool-mapper.py)

| Form of the source condition | FirstPath lines / bytes | Reachable lines / bytes | Maintained lines / bytes |
| --- | ---: | ---: | ---: |
| Original | 232 / 12,556 | 7,067 / 374,486 | 7,790 / 415,152 |
| Independent boolean results | 268 / 14,315 | 7,103 / 376,245 | 7,826 / 416,911 |
| Initial bound and residual interval | 267 / 14,432 | 7,102 / 376,362 | 7,825 / 417,028 |

The measured quantitative version built both default Lake targets, including the source and publication proofs. The complete two-product/proof group is 13,631 lines and 759,624 bytes. A jointly permitted in-file placement would change both price and coverage. [Measurement](../../../measure-theory.py) · [Feasible inter-LOAD control](pool-gap.py)

To reconstruct the quantitative module against the exact surrounding theory, use the project's Lean 4.36.0-rc2 SDK and the corresponding built editor package. From the Lean checkout run the following.

```sh
evidence="$PWD/research/denotation/tests/growth"
work=$(mktemp -d)
trap 'rm -r -- "$work"' EXIT
git archive 39c32eaf3 theory | tar -x -C "$work"
ln -s "$PWD/editor" "$work/editor"
(cd "$work" && patch -s -p1 < "$evidence/pool-mapper.patch")
(cd "$work/theory" && lake build patchelf-theory ElfTheory)
python3 -B "$evidence/pool-mapper.py" "$work/theory/.lake/build/bin/patchelf-theory"
```

Applying `pool-mapper-booleans.patch` after the quantitative patch reconstructs the independent boolean variant. On that source, replacing `(!a.1 || b.1) && (!a.2 || b.2)` with `!(a.1 && a.2) || (b.1 && b.2)` reconstructs the grouped implication. The replay accepts their binaries with `--booleans` and `--grouped` to reproduce the two refutations. [Reversible comparison](pool-mapper-booleans.patch)

| Variant | FirstPath source SHA-256 | Normal executable SHA-256 |
| --- | --- | --- |
| Grouped | `50dc7a95de10c147331ec24a74c6888aecb6e65d56afc95c8fa3eb73848f8826` | `86722b897912bd2c78bc0d328d99cd409f26ffd214be705f024a459604cdd82a` |
| Independent booleans | `ff3b178be310e52bbbd5ff7493d33d52af93190786dd88ce081029983f8cb225` | `05448ba03f3702c8f73819527c9cf7ae67fc35102a2cda54e5797e02f0691faf` |
| Residual interval | `654bec7c498ea709db8404fca72d40580e156dadbb28be50c3fef8e256ed8deb` | `f2b099fe72602b8668d9cc649c8819cbaf469ed04583f2a9a7ece9a8635cdc94` |
