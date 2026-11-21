# Replaying standalone dependency edits after two additions

Case 71 starts each removal and replacement from the same twice-edited package. On the selected native build, the header-selected names are correct in all six results. At the original address the compiled program still reads the three names from before the edit. A fresh root replay using executable SHA-256 `067601fe6bf08e48011667eed3a5ceebbdb197ee18c867fd518e5008cb175f9d` reproduced all six failures. The staged candidate passes all ten setup and edit commands through the Lean interpreter. The [paired guest runs](../../cross-operations/README.md) independently check what the compiled program prints. [Original invocation and results](receipt.json).

The test sources are in commit `9b8185aa404d6d8892c826a1dea2bd7935f7a652`. The test-only change is held separately from the selected product and its reported 158-case suite. To compare an editor, set `PATCHELF_BIN` to its absolute path and run the following from the repository. The test accepts `--only remove` and `--only replace` after the script name.

```sh
(
  set -eu
  test_dir=$(mktemp -d)
  trap 'rm -rf -- "$test_dir"' EXIT
  git archive 9b8185aa404d6d8892c826a1dea2bd7935f7a652 lean/tests | tar -x -C "$test_dir"
  sh "$test_dir/lean/tests/cases/71-cli-edit-needed-anchor.sh"
)
```
