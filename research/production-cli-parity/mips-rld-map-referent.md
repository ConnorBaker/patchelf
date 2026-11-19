# MIPS debug-map referent when the named section is absent

This is a finite production-profile correction, not a general MIPS ABI or debugger-equivalence theorem. The class-selected allocating writer keeps the source DYNAMIC mapping. Merely copying upstream's missing-section fallback can therefore introduce a loader write into a read-only LOAD.

The official MIPS `main` source is SHA-256 `d6576db36bb94157601b75d8e6d8c5e3ffb0403a0c0811b9881bf17a1812e43d`. Removing `.rld_map` with the actual cross objcopy gives `2ab744e33712a34e446c25ba21b8c39cb9accc1ea8cd9da38ea0b64812c810b6`. The relative entry still denotes a meaningful numeric location:

```
slot VA 4194956 + relative word 130436 = referent VA 4325392
```

The unchanged absolute `DT_MIPS_RLD_MAP` also holds 4325392. Source and emitted LOAD descriptors cover this pointer with flags 6 (RW), VA 4325368, file size 92 and memory size 16777336. The exercised destination is file-backed; the implementation permits writable zero-fill destinations, but this example does not test that branch.

`repairMipsRldMap` elects the named section when available. Without it, the source relative entry supplies the numeric referent, and any absolute entry must agree. It requires exactly one complete writable memory owner in source and result, rejects partial/nonwritable owners, and recomputes the relative word at the actual output slot. The independent absolute word is retained. This is a supported-profile restriction and referent-preserving realization policy.

The upstream scalar writer recomputes relative words when rewriting DYNAMIC, writing zero if `.rld_map` is missing. On this exact short-path control its output also keeps the relative slot read-only: zero points at the slot itself, and the guest segfaults. The Lean writer deliberately preserves the independently writable numeric referent instead. No-op requests retain all bytes; fitting requests do not invoke table rewriting. Existing version-table eligibility restrictions on fitting replacements remain in force.

The portable regression is `tests/test-class-needed-foreign.py PATCHELF SUITE_ROOT`. It pins all official fixture hashes, independently reads runtime string names through actual `DT_STRTAB` and `DT_STRSZ` LOAD mapping, requires the MIPS relative tag, checks source/result referent equality, and runs the i386/MIPS guests. Removal of required `libfoo.so` is a structural-only case; it has no successful-launch claim.

The additional missing-section path-search control sets RPATH to the actual official library directory and launches qemu-mipsel with `-U LD_LIBRARY_PATH`, so dependency resolution exercises the emitted path. Guest launch and numeric mapping are measured; no live debugger interaction is measured.

Final integrated source `ce64dc3b741ade614bc5037676c8dd1ff705bb61`, executable SHA-256 `025b242ae50cf413cc510885188f7ea2c6bd814891b72fd4708bb7d2a2b91b57`, passed all seven foreign controls. The additional actual-RPATH control returned 46 with the complete expected four-line guest output. [Generated evidence](mips-rld-map-final.json) records all fixture/request hashes, outcomes and the final source/result pointer permissions. The singleton owner built this executable; this evidence pass started no independent build.
