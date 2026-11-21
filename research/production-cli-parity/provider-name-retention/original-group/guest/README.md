# Which filter does the relocated executable load?

The original package requests filter `a`. The command sets RUNPATH to `$ORIGIN/b` and changes dependency `libchoice.so` to `VER_2`. The mapped FILTER string starts inside the old RUNPATH. Both NEEDED and the version-provider filename are part of the dependency edit. The filter name is a retained observation.

Two guest search directories each contain the original and replacement providers. Install the original provider a second time under filter name `a` and the replacement under `b`. Vary their availability independently in both directories. Ordinary dependency providers remain installed throughout.

| Published image | Neither filter | Only a | Only b | Both |
| --- | --- | --- | --- | --- |
| Original e98ed1738 | missing a | 35 | missing a | 35 |
| Selected c92 executable, cedcaaf90 | missing b | missing b | 88 | 88 |
| Joined realization, f740e533d | missing a | 35 | missing a | 35 |
| Upstream 2b4b49d3, a5bc5d98b | missing dependency | missing dependency | missing dependency | missing dependency |

All missing-library exits were 127. Lazy and eager binding agreed in all sixteen cells. The upstream executable requested a dependency of 33 uppercase Z bytes. The selected executable and upstream each exited zero when writing the file. The independently re-elected linked names satisfy the command on both native outputs. Only the repaired image in this comparison satisfies both requested names in the mapped role while retaining its original FILTER. The guest outcomes establish the consequence of that difference for this package and provider arrangement.

The replay executes both native editors and verifies their exact output hashes. It takes the candidate image from its frozen Lean result. It verifies original, candidate, providers, emulator and guest interpreter by digest. Regenerate the candidate through the parent experiment when comparing another writer. An exploratory invocation read a mutable output filename after it already held the repaired file. The recorded replay selects each file by digest. [Recorded 32 guest executions](results.json) · [Replay](replay.py).

Run `python3 replay.py --selected C92_NATIVE --upstream UPSTREAM_NATIVE --qemu QEMU_I386 --sysroot I386_SYSROOT`.
