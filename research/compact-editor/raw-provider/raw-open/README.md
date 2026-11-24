# Open provider paths as POSIX bytes

A GNU executable searches two directories for one SONAME. The first DSO returns 17 and the second returns 41. Change the final byte of the first directory name to `0xff` both on disk and in RUNPATH. The original still prints 17. The selected 4.29 editor refuses SHRINK before opening that provider. Upstream and both raw-open candidates publish a file whose path retains the raw spelling and whose process prints 17. Substituting a wrong-class DSO in the first directory makes the original print 41. Both candidates preserve 41. Upstream removes the second directory and the resulting program exits 127. [Native generator and checks](replay.py) · [Prior ELF class comparison](../README.md)

Only the filesystem read and its diagnostic label change. The existing Lean function still validates the first 52 bytes and compares ELF class and machine. It rejects interior NUL and hands a terminated copy of the original pathname to POSIX `open`. For diagnostics it uses the UTF-8 spelling when valid or a printable array of the original bytes otherwise. The private C bridge uses `O_CLOEXEC`, `fdopen` and the same bounded `fread` as the pinned runtime. Open errors carry the label and read errors preserve the runtime's unlabeled form. The existing caller treats ENOENT as a miss and propagates other errors. Cache construction keeps its independent raw readability predicate. [Patch](raw-open.patch) · [Existing compact provider](../../../../editor/Editor/SearchPath.lean) · [Lean runtime](https://github.com/leanprover/lean4/blob/v4.29.1/src/runtime/io.cpp#L385-L425)

The earlier larger editor separates raw bytes from a diagnostic name in the same way. Its helper limits the read to `stat.st_size`. An inherited pipe exposed through `/proc/self/fd` reports zero size even with a full ELF header waiting. The original UTF-8 reader and both new raw readers accept the header. Bounding by that stat would return zero bytes. This control concerns header eligibility. The two ordinary DSO files above exercise package execution. [Earlier raw reader](../../../../lean/ffi/posix.c#L24) · [Earlier caller](../../../../lean/Patchelf/Elf/ShrinkPath.lean#L34) · [Pipe control](replay.py)

The matrix varies the first provider among compatible, wrong-class, wrong-machine, missing, malformed and unreadable files. For valid UTF-8 the selected and both new editors matched status, stdout, stderr, output bytes and permissions. The two new compilers matched those effects on raw names too. A permission or short-header error leaves the destination sentinel untouched. The original loader can still use the fallback DSO when the first file cannot be opened. After an earlier ENOENT, an existing short file still causes the compact command to refuse. Upstream skips it on this specific input. Direct library calls reject valid- and invalid-UTF-8 paths with embedded NUL. An ELF C string terminates at its first NUL, so the ordinary command cannot submit the bytes after it as part of that pathname. [Package outcomes](replay.py) · [Library boundary](Nul.lean)

| Source | Ordinary Lean | Lean including prior proof clients | C / Lake | Native bytes |
| --- | ---: | ---: | ---: | ---: |
| Selected 4.29.1 scanner | 3,234 | 3,992 | 43 / 16 | 6,762,024 |
| Raw 4.29.1 scanner | 3,237 | 3,995 | 66 / 16 | 6,836,296 |
| Prior 4.36.0-rc2 core splitter | 3,231 | 3,990 | 43 / 16 | 7,975,352 |
| Raw 4.36.0-rc2 core splitter | 3,234 | 3,993 | 66 / 16 | 8,024,168 |

The three added Lean lines declare the private effect in the existing module. The 23 C lines are linked through the existing output object. The pure shrink calculation and its original-source proofs did not change. Proof-inclusive totals carry forward the earlier counts. On the joined RC candidate both first-provider modules re-elaborated and `leanchecker --fresh Read` passed, including the theorem without a separate original-split agreement premise. It quantifies over a stable provider relation. A live filesystem can change during or after a command. [Earlier cost accounting](../component-split/README.md) · [Source theorem](../first-selection/README.md)

## Reproduce

For 4.29.1, extract `git archive 7dbec484bdc6dd670318a3cdd3f093822ccd4549 editor` into a temporary directory. Apply [raw-open.patch](raw-open.patch) there with `patch --fuzz=0 -p1` and run `lake build patchelf` from `editor` using the pinned SDK.

For 4.36.0-rc2 extract `d551bde9a5b7e65c0b33d52d09c54bf9569b2baf`. Inside `editor`, apply [split.patch](../component-split/split.patch), replace `Batteries.Data.List.Basic` with `Init.Data.List.SplitOn.Basic`, apply [migration.patch](../component-split/migration.patch) and set `lean-toolchain` to `leanprover/lean4:v4.36.0-rc2`. Apply the same raw-open patch from the parent directory and build the ordinary target. The patch SHA-256 is `7bc763f126284a8a5d75066eb69bd4450de2ad067f94e285571783781f882eb3`. [Compiler recipe](../component-split/replay.py)

| Native | SHA-256 |
| --- | --- |
| Selected | `68f31e0690665445e89d584c5a2c3c79913b6cfbac7e2c6643e07f2372a04e74` |
| Raw 4.29 | `d363b85bc3969c55456d5ca4c79ecc5a8e7f4b6fcb8d99a7f5a744fdd9700787` |
| Raw 4.36 | `dbff2f6f98339a003ee1601eac122517752d5d7765801494e609d4ebc9fbc03a` |

Run `python3 replay.py UPSTREAM_2b4b49 SELECTED RAW_429 RAW_436` as an unprivileged user on Linux/glibc with a native C compiler. For the direct NUL test, point `P` at this packet and run from each built editor with the matching SDK on PATH.

```sh
cc -shared -fPIC -I"$(lean --print-prefix)/include" Editor/output.c -o "$PWD/raw-test.so"
LEAN_PATH="$PWD/.lake/build/lib/lean" lean --load-dynlib="$PWD/raw-test.so" --run "$P/Nul.lean"
```
