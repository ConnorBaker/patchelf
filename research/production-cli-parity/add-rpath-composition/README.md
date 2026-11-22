# What composes when a package adds RUNPATH components?

For one ADD request, let `x` be the selected original path bytes and `y` the supplied component. If `x` is empty the result is `y`. Otherwise it is `x ++ ":" ++ y`. An empty `y` therefore appends a trailing colon to a nonempty path. The selected Lean executable and upstream C++ both use this operation. Selecting the original path, deciding whether an entry exists, and finding bytes to realize the result are additional obligations. [Source extraction from selected Lean commit 92d3438f4](kernel.py) · [Pinned upstream append](https://github.com/NixOS/patchelf/blob/2b4b49d36b62690860414dd127f567be4f1f3208/src/patchelf.cc#L1716-L1720) · [Upstream selection and ADD](https://github.com/NixOS/patchelf/blob/2b4b49d36b62690860414dd127f567be4f1f3208/src/patchelf.cc#L1841-L1884).

Regrouping three byte strings preserves this result exactly when the initial string is empty or the middle string is nonempty. If the initial path is nonempty and the middle component empty, regrouping loses one colon. The operation on raw byte strings therefore cannot supply a semigroup. A sequence of executed requests already has the appropriate structure. Concatenating request lists acts by applying the first list and then the second. Lean's existing `List.foldl_append` proves this for every initial value, without restrictions on the components. The proof uses the exact selected definition extracted from its pinned Git blob. [Two checked laws](Operation.lean) · [Source and kernel replay](kernel.py).

When linked and mapped strings have separate backing, the selected Lean ADD and SET have different admission behavior even if they should realize the same requested spelling. [Native paired commands and actual loader results](role-transfer/README.md).

## Native package consequence

A GNU AArch64 DSO depends on a uniquely named provider. The client opens the DSO by absolute path, with the provider present only in the process's current directory. The original RUNPATH is `$ORIGIN/absent`. Write `old` for that spelling and `tail` for `$ORIGIN/tail`. Both directories are missing. The table gives the result on upstream master `2b4b49d36` and selected Lean `92d3438f4`. The dynamic loader uses an empty directory entry to search the working directory. [ELF gABI dynamic search path](https://gabi.xinuos.com/elf/08-dynamic.html#shared-object-dependencies).

| Executed command(s) | Resulting RUNPATH | With provider in working directory | With empty working directory |
| --- | --- | --- | --- |
| Original | `old` | Missing | Missing |
| ADD empty | `old:` | 917 | Missing |
| ADD empty, then ADD tail on that output | `old::tail` | 917 | Missing |
| One argv with ADD empty and ADD tail | `old:tail` | Missing | Missing |
| ADD tail alone | `old:tail` | Missing | Missing |
| ADD the component `:tail` | `old::tail` | 917 | Missing |

A repeated ADD option in one argv keeps the final operand. Both tools emit byte-identical files for the repeated-flag and single-tail commands within the respective implementation. Conversely, the two successful ways of obtaining `old::tail` give different files even within each implementation. The declared NEEDED name survives in every file. Each load runs in a fresh glibc process with loader environment overrides removed. This tests one matched dependency, RUNPATH and environment. [Receipts and complete file hashes](package-results.json) · [Actual fixture, edits and loads](package.py) · [Upstream operand parsing](https://github.com/NixOS/patchelf/blob/2b4b49d36b62690860414dd127f567be4f1f3208/src/patchelf.cc#L3164-L3173).

Run `python3 -IB kernel.py REPO LEAN_4_29_1_BIN` to check the extracted operation and laws. On GNU AArch64 Linux, `python3 -B package.py UPSTREAM_NATIVE LEAN_NATIVE` verifies the two binary hashes, builds the fixture and repeats the edits and loads. It removes its temporary directory on exit. The byte equation alone proves neither source eligibility nor success of a file edit.
