# Resolution cache and original GNU note owners

Keep the shipped writer for this comparison. The candidate that dedicates a program header to the cache makes genuine C++ follow-on edits work and removes eight Lean lines. It also loses an official cache rebuild and an admitted package that reads one byte of the ELF header. Rebinding a single GNU build-ID section instead keeps the header count, but changes what a named-section reader returns. The first SONAME comparison is independently pinned. [Package and header observations](results.log) · [Section-coordinate reader](rebind.log) · [Whole-suite comparison](whole-suite/) · [First SONAME](../../shared-path-inventory/no-clobber/first-soname/README.md)

## Which ELF meanings distinguish the constructions?

An allocated section yields a file interval, a virtual interval and the bytes read through each. A program note yields its own intervals and decoded records. Two headers can elect the same property bytes. Glibc also exposes the program directory itself through `dl_iterate_phdr` and, for the main executable, `AT_PHDR` and `AT_PHNUM`. The selected writer copies one original segment's records ahead of the new cache record and redirects that program header. The original named SHT_NOTE still selects its old backing. The glibc note scanner and the named cache reader agree, yet C++ can refuse the next edit because no section describes the beginning of that moved segment. Upstream's actual normalizer scans SHT_NOTE starts across the full PT_NOTE file span when a note section is replaced. [Selected writer](../../../../editor/Editor/ResolutionNote.lean) · [Lean observations](../../../../editor/Editor/ResolutionView.lean) · [Upstream normalization](https://github.com/NixOS/patchelf/blob/2b4b49d36b62690860414dd127f567be4f1f3208/src/patchelf.cc#L1248-L1307)

The dedicated candidate gives the existing allocator the option to describe its payload with an additional program header. The cache's own SHT_NOTE and PT_NOTE select its same bytes. Every old GNU note keeps its segment, section, file offset, virtual address and payload on the positive cases. The upstream producer also adds a LOAD and a NOTE, although its later relayout can use a different number of headers. The existing Lean theorem about `inspect` after successful publication still compiles. It establishes the cache readings. Preservation of each GNU note across arbitrary accepted inputs and a source-only success theorem remain open. [Candidate patch](dedicated.patch) · [Upstream cache publication](https://github.com/NixOS/patchelf/blob/2b4b49d36b62690860414dd127f567be4f1f3208/src/patchelf.cc#L2502-L2559) · [Live process reader](observe.c)

| Native AArch64 input and observation | Selected writer | Dedicated candidate |
|---|---|---|
| GNU build-ID DSO with first DYNAMIC row subscriber, followed by C++ SET SONAME | C++ refuses normalization | C++ publishes. The cache survives. C++’s subsequent DYNAMIC rewrite changes the subscriber. Lean SET preserves it. |
| GNU property and build-ID DSO whose property has both PT_NOTE and PT_GNU_PROPERTY owners | C++ SET refuses after successful BUILD | C++ and Lean SET preserve the original named and runtime GNU values and run to package status 1 |
| First RX LOAD has BSS, including a live zero where the disk file holds 113 | BUILD retains the zero | BUILD retains the zero. Both successor editors publish. |
| Original build-ID program header has different valid file and mapped descriptors | BUILD refuses | BUILD preserves the two original byte strings independently, including the named GNU section |
| Main executable imposes an external limit of 10 active headers | 9 original, 10 after BUILD, process exits 0 | 11 after BUILD, exits 1. C++ produces 13 and exits 1. Each live count agrees with the fresh file. |
| Working 254-header DSO with a named object at the high byte of e_phnum | Native BUILD yields 255. The byte stays zero. | The proposed 256 changes the byte. BUILD refuses and preserves the destination. |

Identical BUILD on the dedicated output returns byte-identical files. C++ and Lean RPATH changes remove the cache, then fresh Lean BUILD uses the new path. The named GNU bytes, running GNU records and package result survive these operations on the property fixtures. An upstream-produced cache is also accepted by subsequent Lean SONAME. The main-executable limit is an explicit unenrolled process policy. The high-byte DSO is a separate declared reader for which the candidate safely refuses. The property source uses GNU ld and branch-protected AArch64 code without startup objects. Including startup objects built without BTI under forced BTI produced a SIGILL even on a control, so that configuration cannot distinguish the editors. [Fixture generator and assertions](replay.py) · [Observed results](results.log)

On that exact 254-header source, the original PHT ends at the first LOAD's end. A zero span beyond it fits a PT_NOTE row and the cache record. Extending that LOAD by the two payloads gives the original independent NOTE readers, 255 active headers and a zero high byte. Subsequent Lean SET keeps 255 while ordinary C++ SET reaches 256 and changes the fixed byte. This by-value fixture construction establishes feasibility on that input. It has no general production placement or proof status. The dedicated candidate's official executable also rejects `--build-resolution-cache` on `main-stale` after stale-cache erasure, where the existing allocator cannot fit the larger PHT. [Exact arrangement](replay.py) · [High-byte and loader readings](results.log) · [Paired official runs](whole-suite/)

## Single-owner rebinding and anonymous sections

The second native uses the selected writer and chooses a 4-aligned-or-less complete note with exactly one coextensive compatible SHT_NOTE. It checks both file and virtual overlap for other note sections, PT_NOTE and PT_GNU_PROPERTY. It rebinds the original named section in the emitted directory. On the ordinary build-ID DSO, both builds produce 10 headers and the same GNU build ID. Ordinary C++ SET accepts the rebound output. A separate executable opens the returned file, follows e_shoff and e_shstrndx, elects the build-ID name and tests sh_offset and sh_addr. Both origins change from 568 to 197168, and the reader changes exit from 0 to 1. The unique-note guard also refuses a working property-only DSO with a shared PT_NOTE and PT_GNU_PROPERTY. Its 32-byte property record is valid through the four-byte and eight-byte segment alignments in the test. The selected command builds a cache and retains the decoded property there. [Alternative patch](rebind.patch) · [Section reader](section-coordinate.c) · [Double-owner and ordinary replay](rebind.py) · [Results](rebind.log)

A third native leaves old named sections at their original coordinates and appends an anonymous SHT_NOTE describing the copied GNU prefix. C++ can normalize the records. Its subsequent section writer looks up the empty name and treats the null section as another row to rewrite. Ordinary SET then refuses with `data offset extends past file end`. Adding a row that satisfies the normalization loop alone is insufficient for this actual consumer. [Anonymous alternative](anonymous.patch) · [C++ debug trace](anonymous.log) · [Upstream name lookup and replacement](https://github.com/NixOS/patchelf/blob/2b4b49d36b62690860414dd127f567be4f1f3208/src/patchelf.cc#L607-L708)

## Whole command cost and reproduction

| Build from 5430b9796 | Command Lean lines | SHA-256 prefix |
|---|---:|---|
| Selected | 3,272 | 5adb124a |
| Dedicated PT_NOTE | 3,264 | b74c68c7 |
| Single-owner rebinding | 3,279 | 69e03ba9 |
| Anonymous prefix section | 3,274 | 7c210aef |

All four keep 66 C adapter lines, 16 Lake configuration lines and the same supplied proof sources. These command-line counts use the preceding packet’s executable import boundary. The eight-line reduction combines two extra allocator lines with ten fewer cache-writer lines. This comparison does not claim a reduction at matched behavior or guarantees. [Baseline accounting](../../shared-path-inventory/no-clobber/first-soname/README.md) · [Paired official and maintained suites](whole-suite/)

Extract `git archive 5430b9796 editor` separately for each binary. Apply exactly one indicated patch at the extraction root and run `lake build` inside its editor directory with Lean 4.36.0-rc2. Build pinned upstream `2b4b49d36` with the maintained comparison helper. On an AArch64 GNU/Linux system with GNU ld and glibc, run the following from this packet. The Python scripts allocate and clean their private fixture directories. [Build helper](../../../../editor/tests/comparison.py) · [Dedicated complete native hashes](results.log)

```sh
python3 -B replay.py /path/to/selected /path/to/dedicated /path/to/upstream
python3 -B rebind.py /path/to/selected /path/to/rebind /path/to/upstream
```

The single-owner executable SHA-256 is `69e03ba9323c1289bdaa9b6403641b7c19a184e982bd7944f9578422627618dc`. The anonymous executable SHA-256 is `7c210aef29e424354e080bc875075e65e253f5f3612bd592c6cda1eb55f456c3`. Its debug trace comes from building the linked DSO with the prior SONAME packet’s `cache.build`, running the anonymous executable with `--build-resolution-cache`, then applying C++ `--set-soname /old/search` with `PATCHELF_DEBUG=1` to that file. [Prior fixture](../../shared-path-inventory/no-clobber/first-soname/cache.py)
