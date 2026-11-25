# First search-path insertion with retained virtual-address reads

The verified sources are tagged locally as `lean-patchelf-placement-preview` at `dae6aaf2679999501cadb735e97a36715c9dc2a8`. All seven changed file hashes match the independently qualified build. [Executable](../../../../../../editor/.lake/build/bin/patchelf-ed7b3c07) · [Source hashes](qualification/subject.json)

Applying the seven-file patch to `84afd16543d37709cacffd22b4c649c59af77f24` builds the ordinary AArch64 executable `ed7b3c07`. A first RUNPATH or forced RPATH can coexist with declared objects in the original ELF headers, including when the new path exceeds the available prefix beside the finalizer array. [Distribution patch](release.patch) · [Native and source digests](result.json)

## What constrains the placement?

The loader follows the active DYNAMIC pointer to its finalizer array. Compiled code can hold the address of an individual array member. Prepending the legacy finalizer eight bytes before the first original member preserves that address. Version definitions and the growing string pool can live elsewhere if the loader and linked tables elect the requested data. A real application comparing its named cell to the active slot distinguishes member identity from calling the right target. [Native discriminator and ablations](../fixed-and-free.md)

The constructor tries aligned prefixes on the same pages as the original array, in increasing length. It first places the version records and pool in the prefix. When every packed offer fails, it calls the existing general allocator for these two objects and requires only eight prefix bytes for the anchored callback. Both choices use the same sequence of header, section and operand assignments. A split allocation re-elects the staged program directory before changing its entries. The constructor projects the ordered writes onto an original byte view to test a choice and re-elects the mappings on the emitted file. The previous CLI writer still wins if it succeeds on the original. [Implementation and selection](release.patch) · [Kernel-checked equality between projected and emitted windows](../feasible-prefix/proof.json)

For each original compatible supported page size, the maintained reader compares a subscriber at the **same virtual address** in the two files. The original symbol and relocation readers elect the intervals. The program headers are elected separately on each file, so the winning LOAD can supply different physical offsets. The reader partitions intervals at mapping and file/zero boundaries, distinguishes an absent reading from a readable value, and compares implicit zeros to materialized bytes. It checks both cleared partial pages and the Linux-main case in which a nonwritable partial file page survives. New metadata must also avoid startup relocation destinations. The conclusion covers the editor's elected readers and both defined initial-value interpretations. [Mapped-value law and controls](../observed-writes/) · [Main versus dlopen](../../../../page-tail/typed/README.md)

## What does the public law predict?

On a qualifying original, the dependent offer identifies the independently elected reader list and proves that rereading it on the published file retains the observed values. The offer also establishes finalizer values and addresses, debugger slot, linked and compiled path readers, DYNAMIC geometry and versioned export. The publication theorem states the effect of actual in-place argv, including the original-before-edit report. The refusal certificate derives the earlier writer's diagnostic when both constructors are unavailable. Some runnable files exceed the scope of the source qualifier, including a private zlib executable whose original GNU hash reader rejects the chosen symbol. [Qualifier and argv equations](release.patch) · [Earlier scope boundary](../../version-meaning/publication/page-domain/README.md) · [Running packages](qualification/README.md)

The 37 older registered types and axiom sets retain their digest. Of the six additional registered callback entry and record types, only the constructor of `CallbackSource.Offer` changes, gaining the subscriber result. The three public entries, `Publication.fileLaw` and `Publication.mk` retain their individual kernel type digests. [Type probe](Roots.lean) · [Before and after](variants.json)

| Independently linked reader | 205-byte path | 8,192-byte path |
| --- | --- | --- |
| Stock, canonical LOAD offset byte, LOAD file-size byte, or mapped alias | Qualified success | Qualified success |
| Program-header count byte or third program-header offset byte | Qualified success | Qualified refusal |
| Full LOAD offset word and program-header count together | Qualified refusal | Qualified refusal |

The paired reader prints `42 2384 11` on its original. Packing changes the full offset word, and moving the program directory to a new LOAD changes the count. Both requests refuse and preserve the file. Each original ran with omitted-page RUNPATH and explicit 4 KiB forced RPATH. The 28 source predictions cover 20 publications and eight refusals. Both print orders gave the predicted bytes or diagnostic and the original process readings in all 56 calls. [Paired application](pair.c) · [Source and process experiment](check.py) · [Exact cases](result.json)

## Complete cost

| Ordinary native | Runtime lines / bytes | Additional proof lines / bytes | Total lines / bytes |
| --- | ---: | ---: | ---: |
| Tagged predecessor `b929868c` | 4,321 / 238,574 | 3,851 / 228,775 | 8,361 / 474,618 |
| First guarded readback `552e6e71` | 4,357 / 240,677 | 3,871 / 230,169 | 8,417 / 478,115 |
| Bounded anchored search `fa3251df` | 4,379 / 241,703 | 3,861 / 229,716 | 8,429 / 478,688 |
| Bounded and freely placed payload `113c7763` | 4,396 / 242,799 | 3,861 / 229,716 | 8,446 / 479,784 |
| Both partial-page readings and revised admission `ed7b3c07` | 4,405 / 243,334 | 3,861 / 229,716 | **8,455 / 480,319** |

Every total includes the same 189 lines and 7,269 bytes of adapters and build inputs, with 78 distinct files in the final closure. The final candidate adds 94 lines and 5,701 bytes relative to the tagged predecessor. Three window operations move from proof code into the executable. The final same-address reread retires two restrictive physical checks. Both the freely placed and fixed-address constructions remain necessary on the tested programs. The complete implementation still falls short of the small-editor goal. [Variant accounting](variants.json) · [File closure](result.json) · [Complete construction ablations](../fixed-and-free.md)

To build the release on a checkout of the stated predecessor, apply `release.patch` at the repository root, then run `lake build patchelf` and `sh proofs/check` from `editor/`. To reproduce the research receipt in a fresh temporary directory, run `python3 -B replay.py > received.json` from this directory and compare it with `result.json`. The distribution uses the pinned Lean SDK and Batteries dependency. [Cold reproducer](replay.py)
