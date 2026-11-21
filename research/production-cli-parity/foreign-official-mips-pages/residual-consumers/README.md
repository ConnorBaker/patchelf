# Which DYNAMIC rows constrain stationary path replacement?

The runtime path reader selects entries through the first DT_NULL. The upstream editor has a second consumer of the same table. Before replacing or scrubbing the old search path, it counts string users across all physical DYNAMIC rows, including dormant NEEDED, SONAME, RPATH and RUNPATH. An unknown tag after the terminator contributes no such reference in upstream. [Path selection](https://github.com/NixOS/patchelf/blob/2b4b49d36b62690860414dd127f567be4f1f3208/src/patchelf.cc#L1841-L1858) · [Stationary versus allocating decision](https://github.com/NixOS/patchelf/blob/2b4b49d36b62690860414dd127f567be4f1f3208/src/patchelf.cc#L1913-L1947) · [Full reference scan](https://github.com/NixOS/patchelf/blob/2b4b49d36b62690860414dd127f567be4f1f3208/src/patchelf.cc#L2917-L2949)

I replayed forced SET to literal `$ORIGIN/libs` on the installed MIPS32 executable with the existing pool-growth gap occupied. The control family holds the active DYNAMIC rows, both path readings and growth gap fixed. The variants change one eight-byte dormant row. Both editors received the same file in each pair. The replay checks that input bytes survive and reads the selected and original indices from the emitted ELF. [Generator and reader](compare.py) · [Complete results and file hashes](35e6.json)

| Dormant row | Upstream output | Lean 35e6ec00 output |
|---|---|---|
| Existing zero | 71,420 bytes, original index names the new path | Identical file |
| Unknown, numeric value equal to the path index | 71,420 bytes, original index names the new path | Refuses allocation |
| NEEDED naming the original path | 136,956 bytes, original index still names `/nonexistent` | Refuses allocation |

Upstream preserved the complete post-terminator row sequence in all three outputs. The dormant NEEDED case establishes a concrete distinction between current path meaning and a retained raw reference. It also witnesses a placement outside the current Lean growth policy. The native command result covers the written files. Process startup is a separate observation. [Three source and six command results](35e6.json)

With the growth gap free, all six commands succeed. Both editors preserve every dormant row word. On the dormant NEEDED source, the Lean output leaves the original index pointing to an empty string, while upstream retains `/nonexistent`. Checking the residual row alone or checking the active RPATH would certify this incorrect cleanup. This is a retained-reference failure on an accepted output. On the dormant unknown source there is no registered string reference at that numeric value. [Free and occupied results](growth-comparison.json)

The one-line stationary successor at `ded11872` examines unsupported tags in the active prefix while keeping its full physical check for the known string references. I independently executed its real Main through Lean on both dormant-unknown files. The free-gap output SHA-256 starts `6f394f6e`, the occupied-gap output `b4e70001`. Both match full upstream bytes. The allocated dormant NEEDED problem remains in this revision. [Source, complete differential grid and guest evidence](stationary/README.md)

The composite growth candidate `c6c9dc6c` uses the existing aligned file insertion and observes the physical suffix plus its referenced strings in the reopened pool. I checked the two known-NEEDED cases again through the literal Lean Main. Free and occupied growth both retain the raw suffix and the old spelling at index 205. Both put the selected spelling in the pool at file offset 2008 (231 bytes). The output files have 71,420 and 136,956 bytes respectively. [Independent command outcomes](composite.json)

The composed request exposes a remaining difference on the occupied file. Both ordinary ADD of `$ORIGIN/libs` and ordinary SET of `/nonexistent:$ORIGIN/libs` succeed. Forced ADD and the equivalent forced SET both refuse with “appended pool requires unowned backing.” Upstream accepts all four while retaining the dormant dependency. In the candidate the forced request selects the older allocator when the path already has the requested mode and the new text starts with the complete old path and a colon. [Exact input, flags and observed values](composite.json)

Run `python3 compare.py REPOSITORY NATIVE_EDITOR` with a repository containing the pinned upstream Git object. The script compiles the C++ reference from that object, uses the adjacent archived fixture and removes its temporary build and outputs.
