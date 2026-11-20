# RUNPATH as read by the command and by the guest

Two i386 shared libraries export the same function and return 35 and 88 respectively. The executable names that library and searches `$ORIGIN/a`. On the ordinary executable, editing the search path to `$ORIGIN/b` changes its exit from 35 to 88. On the page-sharing executable, the same edit returns success and prints the requested path, but the guest still exits 35. Four tools produced identical edited bytes on the sorted source: selected Lean dab383e, d748161b, e05921e and upstream 2b4b49d. The experiment uses qemu-i386 and the i686 glibc interpreter. [Paired results and executable hashes](native.json) · [Sorted source and four outputs](sorted.json).

The section path starts at file offset 4117. The runtime DYNAMIC string index applied to the mapped pool starts at 20501. A later one-byte LOAD with virtual address 0x8800 maps a different file page over the page containing the pool at 0x8000. The requested path differs at one character. Changing just that character in the effective page of the d748 output selects provider b. Reverting only the nominal character then leaves b selected even though the command prints a. The origin calculation starts separately from the section headers and the mapped PT_DYNAMIC bytes of each input. [Two readings per file](origins.json) · [Independent reader](read-origins.py).

The first generated shadow placed two LOAD headers out of address order. Sorting only LOAD headers leaves the result intact. The sorted input has disjoint nominal LOAD memory extents, ascending virtual addresses and congruent file and virtual addresses modulo 4096. PT_PHDR and PT_INTERP precede all LOADs. This establishes those specific conditions and the observed guest result. The effective page interpretation here is platform-specific. [gABI program headers](https://gabi.xinuos.com/elf/07-pheader.html) · [Sorted origin readings](sorted-origins.json).

The [fixture generator and assembly sources](../../runtime-relocation-origin/implicit/mapped-runpath/README.md) rebuilt both original hashes and both provider hashes from scratch. Re-running all four editors on the newly generated sorted source reproduced the complete sorted.json byte for byte.

Run `python3 sorted-control.py FIXTURE_DIR QEMU_I386 SYSROOT EDITOR...` on a generated fixture containing shadow and the two provider directories. Use a disposable copy because the runner creates sorted-shadow and sorted-edit-N beside the providers. The original shadow and both provider files are read-only inputs to the runner. Pass the generated files to read-origins.py to recover the two strings independently. [Sorted runner](sorted-control.py).

Candidate 3dda81f2 uses the actual i386 page reader for the path and the shared stored-string selector when backing is contested. An independent run of its normal command on a freshly generated sorted input found both strings equal to the request and the guest selected provider b (exit 88). The original source selected a (35). This finite result covers the ordinary set command on this input. Final command composition and source-qualified applicability remain under review. [Exact candidate hash, output hash, addresses and guest result](sorted-3dda81f2.json).

## The DYNAMIC row can also have two origins

A second LOAD page contains a copy of DYNAMIC itself. The sorted input has disjoint nominal LOAD intervals; one ends at the end of DYNAMIC and the next owns the entire GOT. Both path spellings already exist in both string tables. These four inputs differ only in the low byte of the section-selected RUNPATH index at 16224 and the low byte of the mapped RUNPATH index at 28512. The physical static symbol table resolves symbol 7 through its own linked string table to `a` in every case. The guest obtains its function from a provider selected through RUNPATH. [Generator and ordinary command replay](dynamic-rows.py) · [Full inputs, readings, outputs and diagnostics](dynamic-row-control.json).

| Section index | Runtime index | Printed path | Guest exit | Bytes changed to set b by reindexing |
|---|---|---|---:|---:|
| 21 | 21 | $ORIGIN/a | 35 | 2 |
| 21 | 31 | $ORIGIN/a | 88 | 1 |
| 31 | 21 | $ORIGIN/b | 35 | 1 |
| 31 | 31 | $ORIGIN/b | 88 | 0 |

The counts are exact within the family that assigns the two observed row indices and preserves both existing pools. Each proposed output already occurs among the four evaluated files. The candidate with executable hash 24b1c768 accepted all four requests whose text matched the section text without changing bytes, including both cases where the guest still selected the other provider. It refused the four section-changing requests, including both edits between initially agreeing states. The stronger source condition “all old path readings agree” excludes two solvable inputs for set. The new path is supplied by the caller. Add and shrink consume an old path and require a separate account of which old reading they use.
