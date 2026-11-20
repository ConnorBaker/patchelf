# A Nix reference exposed through a data symbol

A real GNU-linked, stripped AArch64 shared object contains the old RUNPATH and a separate SONAME spelling `$ORIGIN/new`. In two variants the exported `stub` is a sized STT_OBJECT in the allocated string pool. Its interval covers either all 32 bytes of the old store hash or the final 31. The consumer loads each source and output afresh and reads that interval through glibc symbol lookup. A separate link-map reader observes the path tag and text. The Nix library scans each actual file for the original candidate. [Generator and readers](replay.py) · [Source of the base DSO](../replay.py) · [Nix scanner](../scanner/README.md)

| Setter for either path mode | Full 32 bytes | Last 31 bytes |
| --- | --- | --- |
| Upstream 2b4b49d and counted comparator f646ffeb | Export changed, reference gone | Export changed, reference gone |
| Joint comparator 1c9bcc72 | Export preserved, reference present | Export preserved, reference gone |
| Constructive control | Point the path entry at the SONAME spelling | Same edit and zero the first unobserved hash byte |

All 16 edited outputs have the requested glibc path and mode. Keeping the full 32 consecutive bytes in the emitted file requires the Nix scan to find this candidate. The last-31 source refutes the analogous implication for a proper suffix. The distinction depends on which bytes the program reads. It does not depend on whether the cleanup implementation overwrites an entire former path. The broader mapped-symbol-table election has its own counterexample where section and runtime symbol types diverge. [Exact source and output digests, exported bytes, paths and scanner verdicts](observations.json) · [Ordinary command comparison](../../../printed-runpath-1c9bcc72/README.md)

To replay, use the parent generator's disjoint.so and store basename on AArch64 GNU/Linux. Compile the existing [path reader](../../public-symbol-choice/mapped-paths/path.c) with `cc -ldl` and supply its binary to `replay.py --base BASE --out EMPTY_NEW_DIRECTORY --scanner SCANNER --path-reader READER --candidate STORE_BASENAME --editor CPP --editor F646 --editor JOINT`. The report keys include each editor's SHA-256.
