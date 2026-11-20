# Provider selection with a retained resolution note

Each row compares the same cached Nix original, its certified 47a03cba stationary proposal and its published ordinary output. All three stages for one role use the same private package directory, basename and process environment. The package contains a real copy of the designated provider. Its contents match the store provider and its inode differs. The library case preloads the elected libnixstore into the installed Nix executable. [Input and ordinary controls](../actual-47/README.md) · [Actual computations](compare.py) · [Receipt](receipt.json)

| Observation | Original | Stationary | Ordinary |
| --- | --- | --- | --- |
| Named and PT_NOTE-selected resolution record | Original record | Same record, including absolute store provider | Absent |
| Raw old store key count, CLI and library separately | 2 | 1, located inside the note | 0 |
| Provider initialized by the designated 2.44 loader | Store | Private | Private |
| Proposed 2.42 cache-aware loader, library list | Store | Private | Private |

All six designated-loader commands returned 0 and reported the dummy store. Substituting the experimental 2.42 loader for full execution of the 2.44-linked client produced SIGBUS in all six stages, including the originals. Its six successful library lists measure lookup only. The stationary notes retain the obsolete store reference in the file. The private placement under a temporary directory gives no evidence of stale provider selection during these commands. A deployment with all search directories below the Nix store exercises a different eligibility condition for the experimental cache.

To replay, run the script with the argument directories below. The checker reads the actual PT_NOTE records, named sections and raw key offsets. It verifies provider contents and identifies selections by filesystem identity. The inode numbers in a fresh run are local to that run.

```sh
python3 compare.py --repo "$RESEARCH" --cached "$CACHED" --ordinary "$PUBLISHED" \
  --proposals "$QUALIFIED" --loader "$PATCHED_GLIBC_242_LD"
```

The cached directory supplies cli-cached and lib-cached. The published directory supplies cli/nix and lib/libnixstore.so.2.36.0. The qualifier outputs are proposed-cli and proposed-lib. The receipt pins the six ELF contents and the alternate interpreter.
