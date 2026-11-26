# Changing the path spelling and mode together

The named, section-linked and runtime readers should each see the requested spelling under RUNPATH, with the original occurrence order, NEEDED and SONAME readings, load mappings and original enrolled ranges preserved. The code derives the spelling write from the bounded original RPATH and the tag write from the original path row. The operand still refers to the original string index. Success carries the selected implementation’s existing file-level `Addition.PathReads` guarantee. The constructor asks `Addition.enrolled?` about both writes and the original DYNAMIC extent together. It retains the original directory by query locality and derives the new bounded spelling from the fitting theorem. It still checks the projected row scan, pool selection, retained names and that the tag write leaves the fitted pool unchanged. The code exercises a research constructor at `88c50dad0`. [Mode constructor](Mode.lean) · [Meaning and public setter](../../../../theory/ElfTheory/Addition.lean) · [Bounded spelling](../../../../theory/ElfTheory/PathFitting.lean)

The replay compiles a shared library with a function that reads a caller-selected byte through its original load address. It changes the defining coordinates of one one-byte exported object in both symbol tables. The same function reads the original tag and complete spelling independently, including when the symbolic object is moved one byte away. Neither input is produced by editing the tag or path operand. On the AArch64 GNU build, the first byte was at VA `0x1fee8`. [Executable controls](replay.py)

| Original exported byte | Force SET to shorter RPATH | Next default SET | Joint constructor | Running result |
| --- | --- | --- | --- | --- |
| Low byte of original tag | Succeeds | Refuses | Refuses | The intermediate file still reads 15 and the shorter spelling. |
| The following byte | Succeeds | Succeeds | Succeeds, byte-identical to the two calls | The original tag address reads 29, the object still reads 0, and the original string address reads the shorter spelling. |

The two licenses belong to different input files when calling the public operation twice. On these two controls the selected composition and the original-source license agree. This test supplies no counterexample to the proposition that every successful pair preserves the original enrolled bytes. That proposition would require transporting the first file’s subscribers across the intermediate election. A running caller observing the original tag address without enrolling it can distinguish the successful conversion. [Public path proof](../../../../theory/ElfTheory/Addition.lean) · [Object election](../../../../theory/ElfTheory/PoolUses.lean)

The installed Conda zstd starts with RPATH `$ORIGIN/../lib`. Selected default SET to `$ORIGIN/p` combined with `libzstd.so.1` → `qz.so` refuses. First setting the path with `--force-rpath` and then running the default combined command succeeds. Joint conversion followed by the selected rename emits a byte-identical file. It reports RUNPATH, compresses and decompresses 35,256 bytes from `/` with the private provider, and exits 127 after provider withdrawal. The executable used in the replay had SHA-256 `5c3fbedff6821a0ae3a65a066165acd1902668030eba26da431a01c657b87671`. [Conda control and payload](../../../../theory/tests/conda_zstd.py)

From the checkout root with the pinned Lean on PATH and the Conda prefix installed at `~/.mamba/envs/handheld`, run the two commands below. The fixtures use a temporary directory which the replay removes.

```sh
(cd theory && lake build patchelf-theory)
python3 -B research/compact-editor/bounded-spelling-roots/mode/replay.py
```

In a three-level package, changing just the parent’s RPATH tag to RUNPATH kept its printed path and lost the indirect provider. Giving the middle library its own path restored the call after moving the package. Both the selected Lean command and upstream exhibited this loader behavior. [Independent loader-scope replay](loader-scope.md)
