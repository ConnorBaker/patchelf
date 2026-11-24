# A second RUNPATH edit after GNU strip

Set an 800-byte RUNPATH on Nix's x86-64 ET_EXEC patchelf 0.19.2 with an 8 KiB or 64 KiB allocation page, strip with GNU binutils 2.46, then set a 1,600- or 16,000-byte RUNPATH. The Lean predecessor prints the original and refuses the second edit. The new editor publishes all four. Bare SET and print-before-SET emit identical bytes. Each file reopens with the requested RUNPATH and executes patchelf through its Nix glibc under QEMU x86-64 user mode. The C++ upstream editor also accepts the second edit on the stripped inputs. [Replay](replay.py)

| First page | After strip, e_phoff / active VA | Former assumed VA | Second SET, e_phoff / active VA |
|---:|---|---|---|
| 8192 | 0x4a000 / 0x45e000 | 0x44a000 | 0x60000 / 0x460000 |
| 65536 | 0x50000 / 0x460000 | 0x450000 | 0x62000 / 0x462000 |

GNU strip repacked the file offsets and retained the virtual addresses of the 14-header table. Only 48 bytes of the 8 KiB assumed 784-byte range are initialized; the rest falls in BSS. The 64 KiB assumption points into a gap. On the predecessor, a 0640 destination retained its exact sentinel contents in all eight refusal controls. Both original images supply five dynamic names, 130 role observations and the original name assignment. The refusal arises while placing the next string table and program directory, before fresh-output validation. [GNU BFD segment reconstruction](https://gnu.googlesource.com/binutils-gdb/+/refs/tags/binutils-2_46/bfd/elf.c#8235)

## Source condition

One explicit PT_PHDR supplies the original program table VA. The source has a single intersecting file LOAD and virtual LOAD, complete initialized coverage, readable flags, an equal translated file offset, and readable effective pages in every compatible page size. The editor checks the original EHDR independently, and retains its existing PT_PHDR row order, extents, flags, alignment, allocation and output checks. A relocation destination anywhere in the old or new active table prevents movement. No-PHDR inputs retain the original selection rule. The output still receives a fresh header-relative table. [Ordinary change](active.patch)

The Lean source theorem takes original directory coordinates and permissions and establishes success of the actual EHDR/PHT inspection extracted from the product. That establishes the newly changed resource check. Complete SET additionally requires string assignment, space, retained observations, fresh interpretation and successful IO. Four actual publications establish those remaining steps for the stated inputs. The ordinary theorem Dynamic.edit_reads still establishes the role-indexed readings and path-retirement effect of each successful edit. [Source conditions](Origin.lean) · [Bound loop and kernel replay](replay.py)

Both 1,600-byte requests yield a 6,637-byte string pool. Keeping all actual package reads and supplying an extra relocation destination at the final byte of the active old PHT causes the allocator to refuse. The exclusive-end neighbor and the former assumed address allow the same plan. These are source-resource variations. No new relocation program was manufactured. After each of the four edits, the original 784 table bytes also survive at their old file coordinates. A separate glibc callback reads all 15 rows of the new active table. [Source probe](Resources.lean) · [Guest reader](guest.c)

Linux v6.12 computes AT_PHDR from the last PT_LOAD covering the starting file byte, plus the offset within that LOAD and load bias. These inputs have a unique full owner. Glibc main uses the supplied table and explicit PT_PHDR to recover the load bias. DSO loading can use its declared PT_PHDR, or select the first rounded mapping covering the whole table while l_phdr is unset. Nominal unique ownership alone does not establish that DSO fallback. [Linux](https://github.com/torvalds/linux/blob/v6.12/fs/binfmt_elf.c#L1188-L1192) · [glibc main](https://github.com/bminor/glibc/blob/glibc-2.39/elf/rtld.c#L1143-L1149) · [DSO declaration](https://github.com/bminor/glibc/blob/glibc-2.39/elf/dl-load.c#L1120-L1122) · [DSO fallback](https://github.com/bminor/glibc/blob/glibc-2.39/elf/dl-load.h#L91-L97)

On x86, the callback compares the full dl_iterate_phdr tables to the reopened main file and real linked libstdc++; it separately checks main's AT_PHDR and AT_PHNUM. The genuine libstdc++ has eleven rows, no PT_PHDR and file/VA 0x40. QEMU supplied the x86 auxiliary vector. A separate native AArch64 GNU PIE and no-PT_PHDR ET_EXEC compare kernel auxv, glibc and disk, verify 24 KiB of BSS and observe provider 17→29, then withdrawal. [Maintained native control](../../../../../../../editor/tests/program_headers.py)

## Compatibility and cost

For all original bytes, headers, retained sources and destinations, alignment, input pages and optional output policies, every prior freshPlace success yields the exact same offsets and ordered writes. One such success on a program directory proves equality for every other call using that directory, including errors under alternate residue choices. The comparison instantiates the earlier function from the pinned Git source. [Allocator comparison](admission.inc)

The same unqualified implication holds at Dynamic.place: any previously successful pool placement returns exactly its original ordered assignments. Earlier tail candidates have identical admission and priority. If the old first or second fresh attempt succeeded, its original directory supplies the affine condition for **both** attempts, including their subsequent poolFields and storage checks. Thus a successful retry retains its previous winner. The two private code projections are definitionally equal to the actual place wrappers. This comparison does not equate every formerly refused command, every other operation's fallback family or external IO outcomes. Public file and process checks above exercise SET. [Winner proof](winner.inc)

| Source | Ordinary Lean | With the 37 public proofs | With C++ and build/audit support |
|---|---:|---:|---:|
| 30327376f | 4,142 | 7,389 | 7,650 |
| 30327376f plus the table-origin change | 4,143 | 7,390 | 7,651 |
| Integrated parent a8fd32b81 | 4,161 | 7,364 | 7,625 |
| Integrated d68ff953a | 4,162 | 7,365 | 7,626 |
| Stock comparison dcf73c108 with independent reader changes | 4,179 | 7,329 | 7,590 |

Only the table-origin change separates the third and fourth rows. The three optional comparison modules compile 330 physical lines, including the reconstituted prior allocator, exact old place / its parameterized form, and the generated new input loop. They are outside the maintained editor. The executable source-resource probe adds 29 separate research lines. The package replay at dcf uses its own native SHA 291f10ad; its source-resource probe and comparative kernels are bound to d68. The four finished package files have identical hashes across all three corrected natives. [Artifact digests and costs](receipt.json)

Archive d68ff953a's editor, use its pinned Lean 4.36.0-rc2 SDK and run `lake build patchelf` and `lake -d proofs build Audit` there. Then run `python3 replay.py /absolute/archive/editor --kernel` with those tools on PATH. Optionally supply `--stock-native /path/to/dcf73c108/patchelf`. The runner authenticates the archive sources, project and external compiler facets, native binary and two stripped packages, builds the source laws, checks live programs, and separately fresh-kernel-checks the winner, origin and 37 public roots. The listed AArch64 host system and Nix package paths supply GNU ELF tools, the x86 executable, QEMU and a cross C compiler for the small observer. [Portable runner](replay.py)
