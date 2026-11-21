# One readable active path per role

On f400bea0, `strict_implies_checker` proves that the actual stationary `setPathRefs` action implies `checkPathRoleRequest` success for any ordered list of roles, with no dependency renames. Each original role has exactly one active, readable path. Its path after applying the chosen replacement equals the caller’s request through the first NUL. This includes a present empty spelling. Choosing `none` retains each original spelling. Choosing `some b` sets the spelling to the common `b`. Across roles, the theorem preserves both list order and each role’s ordered nonpath observations.

The converse has an executable counterexample. Moving the RUNPATH between the two dependencies retains the requested mode, spelling and DT_NEEDED order. Reversing those two dependencies fails the actual checker. The original MIPS file, two emitted files, guest results and negative control are in the [parent packet](../README.md), commit b8c35fcb7. Relative order among DT_NEEDED entries is significant to the dynamic linker. The package may separately depend on other positional tags. [ELF gABI §8.3, Dynamic Section](https://gabi.xinuos.com/elf/08-dynamic.html#dynamic-section)

`normalized` lifts each readable value to `some` and proves the actual `MappedPathSet.normalize` and `setMeaning` equation on a singleton linked role with arbitrary retained symbol observations. `grouped` is the underlying per-role equation used by their mapping over roles. This projection assumes the caller supplied the same observed, readable string rows. The two production readers can recognize different tag sets and acquire different role rosters. ELF parsing, retained symbols, numeric policies and publication have independent obligations. The absence and duplicate-path controls in ProjectionCases exhibit the need for the single-active-path premise.

Replay with the source-bound f400 compiled library on LEAN_PATH and Lean 4.29.1 on PATH, from this directory:

```sh
d=$(mktemp -d)
trap 'rm -rf -- "$d"' EXIT
export LEAN_PATH="$d:$LEAN_PATH"
lean -DwarningAsError=true -o "$d/RoleProjection.olean" RoleProjection.lean
lean -DwarningAsError=true -o "$d/ProjectionCases.olean" ProjectionCases.lean
leanchecker RoleProjection
leanchecker ProjectionCases
```

The 82-line proof leaf imports only production MappedPathSet. The six finite controls execute with Lean’s `#guard`. A preliminary attempt at kernel `decide` could not reduce the compiled byte operations. The general theorems are kernel-checked independently. No writer or native runtime change is involved.
