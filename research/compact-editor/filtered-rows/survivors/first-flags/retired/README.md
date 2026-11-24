# Retiring DYNAMIC after removing a dependency

On a physically relocated GNU library, deleting one Boolean operand in the public CLI admits a flagged combined edit that the joined command refused. The candidate uses the actual output of dependency removal as the input to first NODEFLIB insertion. It reuses the existing object and loader checks in removal and the existing section preservation in insertion. The change adds zero physical production lines. It has only the package and focused regression coverage recorded here. The 6658 suite receipt belongs to the unmodified joined native. [Trial patch](allow-remove.patch) · [Original and serial commands on b836, 6658 and upstream](../README.md) · [Bound experiment](results.json.gz)

Upstream filters the active table in place. When it later relocates a section, the flag suppresses filling the retired extent with `Z`. A previous in-place edit can therefore change what survives at the original address. Upstream also explicitly clears an invalidated resolution note's payload, including on a flagged command. Lean's removal first checks retained initialized objects and permitted runtime writes, then rereads the result through the same name and ordinal readers. The cache wrapper can drop a cache before that compaction. Its drop checks overlapping owners, headers, foreign sections and actual final note absence. [Upstream phase order](https://github.com/NixOS/patchelf/blob/2b4b49d36b62690860414dd127f567be4f1f3208/src/patchelf.cc#L3013-L3030) · [Dependency removal](https://github.com/NixOS/patchelf/blob/2b4b49d36b62690860414dd127f567be4f1f3208/src/patchelf.cc#L1974-L1996) · [Retirement fill](https://github.com/NixOS/patchelf/blob/2b4b49d36b62690860414dd127f567be4f1f3208/src/patchelf.cc#L710-L727) · [Note clearing](https://github.com/NixOS/patchelf/blob/2b4b49d36b62690860414dd127f567be4f1f3208/src/patchelf.cc#L2312-L2331) · [Lean removal](../../../../../../editor/Editor/Dynamic.lean#L1533) · [Cache invalidation](../../../../../../editor/Editor/ResolutionNote.lean#L113)

The package was tested with and without an upstream-built cache and with and without a preceding flagged RUNPATH extension. Each column counts successful combined edits in those four cases. Each successful combined output was byte-for-byte equal to that editor's forward serial output. Each combined invocation printed the original three dependencies before the removal phase. Reopening the result showed two retained dependencies, NODEFLIB, the requested RUNPATH and the `ANSWER_1` version requirement. [48 workflows, snapshots and loader checks](results.json.gz) · [Replay](kept.py)

| Editor | Combined successes | Which source qualified |
| --- | ---: | --- |
| C++ 2b4b49d36 | 4 | All four |
| Joined 6658adc34 | 0 | Final changed-operation guard refused all four |
| Cache-guard alternative ab047c8c | 3 | Refused the cache-bearing input without preceding RUNPATH edit |
| Removed predicate 5a4bcd69 | 4 | All four |

Through the original DYNAMIC virtual address a fresh process read the first NEEDED index and followed the table's STRTAB pointer. It found `libanswer.so.1` at index 43 in forward order and `libdiscard.so.1` at index 27 in reverse order. The entire historical DYNAMIC and dynstr extents survived the last flagged insertion with their **post-removal** bytes. The two editors' absolute layout choices are observable. After the preceding RUNPATH change on the unmarked input, the old table's load-relative STRTAB pointer was 198000 in C++ and 1016 in Lean. Both pointed to the same dependency spelling. The process also read the full original pool at its original address and called the retained functions. With the discarded provider removed it returned 74. Withdrawing explicit zlib or the versioned provider failed. Substituting a provider offering only `ANSWER_2` failed eager loading. Each marked success removed the cache and zeroed all 112 bytes of its former file extent. These tests refute a blanket need for the extra cache guard on this source. [Raw addresses, fixed and active readings, modes and process status](results.json.gz) · [Cache-guard alternative](cache-guard.patch)

A second GNU ld script gave the dynamic table's first index byte a global, size-one ELF object symbol. The client obtained the symbol with `dlsym`, read the byte and called the package. Moving the symbol one byte over kept the package, edit and provider fixed. Each refusal preserved the source and the pre-existing `--output` sentinel, including its mtime. [GNU linker source and executable observer](subscriber.py) · [Symbol and output records](results.json.gz)

| Declared object | Upstream | Joined 6658 | Candidate |
| --- | --- | --- | --- |
| Low byte of first NEEDED index | Succeeds, exported byte changes 48 → 64 | Refuses at initialized-object check | Refuses at initialized-object check |
| Adjacent byte of same word | Succeeds, exported byte stays 0 | Refuses at final changed-operation guard | Succeeds, exported byte stays 0 |

The integrated candidate at `6e2c9c9f8` reproduced both neighboring-byte results with a fresh build of the comparator, the two earlier editors and a new linked package. Native `262628dd` returned 74 on the admitted package. [Independent joined run](joined-subscribers.json.gz)

The candidate also passed the existing `comparison.libraries` and `deletion.check` fixture with the same C++ reference. The first isolated invocation omitted the fixture's loader setup and was discarded. The recorded run includes that setup. The experiment supports composing admitted operations in their actual phase order. Equivalence on arbitrary layouts, independently enrolled observers and other combinations remains open. [Maintained deletion cases](../../../../../../editor/tests/deletion.py) · [Bound sources and result](results.json.gz)

For replay use the little-endian ELF64 Linux/glibc environment of the [parent experiment](../README.md). Build each patch separately on an archive of `6658adc34985872dab13803bcabe5ce8b6845590` with Lean `v4.36.0-rc2` and `lake build patchelf` in `editor`. Generate the moved package with the parent script. Then invoke these scripts with the resulting experiment directory.

```sh
python3 ../replay.py NEW_DIRECTORY CPP B836 JOINED
python3 kept.py NEW_DIRECTORY CPP JOINED CACHE_GUARD ALLOW_REMOVE
python3 subscriber.py NEW_DIRECTORY CPP JOINED ALLOW_REMOVE
```
