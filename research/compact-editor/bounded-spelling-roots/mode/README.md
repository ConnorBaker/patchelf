# Changing the path spelling and mode together

The named, section-linked and runtime readers should each see the requested spelling under RUNPATH, with the original occurrence order, NEEDED and SONAME readings, load mappings and original enrolled ranges preserved. The code derives the spelling write from the bounded original RPATH and the tag write from the original path row. The operand still refers to the original string index. Success carries the selected implementation’s existing file-level `Addition.PathReads` guarantee. The constructor asks `Addition.enrolled?` about both writes and the original DYNAMIC extent together. It retains the original directory by query locality and derives the new bounded spelling from the fitting theorem. It still checks the projected row scan, pool selection, retained names and that the tag write leaves the fitted pool unchanged. The code exercises a research constructor at `88c50dad0`. [Mode constructor](Mode.lean) · [Meaning and public setter](../../../../theory/ElfTheory/Addition.lean) · [Bounded spelling](../../../../theory/ElfTheory/PathFitting.lean)

The replay compiles a shared library with a function that reads a caller-selected byte through its original load address. It changes the defining coordinates of one one-byte exported object in both symbol tables. The same function reads the original tag and complete spelling independently, including when the symbolic object is moved one byte away. Neither input is produced by editing the tag or path operand. On the AArch64 GNU build, the first byte was at VA `0x1fee8`. [Executable controls](replay.py)

| Original exported byte | Force SET to shorter RPATH | Next default SET | Joint constructor | Running result |
| --- | --- | --- | --- | --- |
| Low byte of original tag | Succeeds | Refuses | Refuses | The intermediate file still reads 15 and the shorter spelling. |
| The following byte | Succeeds | Succeeds | Succeeds, byte-identical to the two calls | The original tag address reads 29, the object still reads 0, and the original string address reads the shorter spelling. |

The two licenses belong to different input files when calling the public operation twice. On these two controls the selected composition and the original-source license agree. This test supplies no counterexample to the proposition that every successful pair preserves the original enrolled bytes. That proposition would require transporting the first file’s subscribers across the intermediate election. A running caller observing the original tag address without enrolling it can distinguish the successful conversion. [Public path proof](../../../../theory/ElfTheory/Addition.lean) · [Object election](../../../../theory/ElfTheory/PoolUses.lean)

The old-address function also distinguishes two successful conversions which print the same result. The DSO exports the function `at`, so its name already resides at a second index. A public default SET to `at` changes the operand to that resident name; the original string address still reads `$ORIGIN/old-directory`. The joint constructor fills the old slot and the identical address reads `at`. Both fresh path readers report RUNPATH `at`. A selector that preserves the outputs of successful existing conversions must give those conversions precedence. [Resident spelling control](replay.py)

The installed Conda zstd starts with RPATH `$ORIGIN/../lib`. Selected default SET to `$ORIGIN/p` combined with `libzstd.so.1` → `qz.so` refuses. First setting the path with `--force-rpath` and then running the default combined command succeeds. Joint conversion followed by the selected rename emits a byte-identical file. It reports RUNPATH, compresses and decompresses 35,256 bytes from `/` with the private provider, and exits 127 after provider withdrawal. The executable used in the replay had SHA-256 `5c3fbedff6821a0ae3a65a066165acd1902668030eba26da431a01c657b87671`. [Conda control and payload](../../../../theory/tests/conda_zstd.py)

From the checkout root with the pinned Lean on PATH and the Conda prefix installed at `~/.mamba/envs/handheld`, run the two commands below. The fixtures use a temporary directory which the replay removes.

```sh
(cd theory && lake build patchelf-theory)
python3 -B research/compact-editor/bounded-spelling-roots/mode/replay.py
```

In a three-level package, changing just the parent’s RPATH tag to RUNPATH kept its printed path and lost the indirect provider. Giving the middle library its own path restored the call after moving the package. Both the selected Lean command and upstream exhibited this loader behavior. [Independent loader-scope replay](loader-scope.md)

## Cost of one ordinary constructor for both modes

The [measured patch](shared.patch.gz) replaces the fitting constructor in ordinary SET with one function parameterized by the original mode. For an unchanged mode, `fitWrites` reduces to the original spelling write and `fitRows` to the original rows. For a conversion, the row interpretation changes the tag and the write interpretation additionally encodes that tag at its elected original address. The prior row selector runs first for conversions, preserving its observable choice in the resident-`at` example. Same-mode fitting retains its earlier priority. The original-only fitting theorem still proves the actual file for a same-mode request. Its external proof needs two added unfolding names in one existing simplification. [Original geometry](../OriginalFitting.lean) · [Independent fixed-address control](replay.py)

There are two conversion results. `path_conversion_effect` gives the public meaning of the actual file when `Convertible` and the original change gate hold. A prior successful row assignment already supplies that meaning; the proof uses the two-write assignment when the prior selector refuses. `path_conversion_from_source` additionally identifies the exact two-write file and its retagged numeric row sequence; that selection claim requires the prior selector to refuse. Both laws still require the projected DYNAMIC scan to read the desired retagged rows, the projected pool elections and retained names to agree, and the second write to leave the fitted pool unchanged. The old tag and both write coordinates come from the source. An independent source tag-and-word law deriving these projected conditions remains open. [Exact hypotheses and both proofs](shared.patch.gz)

| Item | Frozen selected | Shared candidate | Difference |
| --- | ---: | ---: | ---: |
| Ordinary `Addition.lean` including the public laws | 488 lines / 28,958 bytes | 539 lines / 32,494 bytes | +51 lines / +3,536 bytes |
| External same-mode proof migration | — | two simplification arguments | +0 lines / +36 bytes |

The native at `2eba74717e1b94c60059b438d884d58d6471b020119de8f61a45ed89454a2d24` passed the strict installed Conda, four Nix boundary, and both shared-label controls. Its upstream suite matched all 74 distinct selected outcomes (75 counted invocations, 18 pass, 48 fail, 9 skip). The aggregate stays unchanged. The shared candidate gives an additional real conversion, with additional maintained proof and a checked projected tag. It remains a research comparison. [Constructor diff](shared.patch.gz) · [Suite harness](../../../../theory/tests/upstream-suite.json)

With the pinned Lean toolchain on PATH, this command builds the candidate in a temporary directory, verifies the migrated same-mode source proof and source probe, and links the ordinary command. The supplied output file is the only retained build artifact.

```sh
python3 -B research/compact-editor/bounded-spelling-roots/mode/build_shared.py /tmp/patchelf-mode-comparison
```

The clean Lake build from the two archived Git revisions produced `bf6bba7dc84c162849c5072f8d9f00cfbd66ca183f3d44d9f04e4e300a239855`. Its full suite again gave 18/48/9 with identical per-script outcomes. Both builds produced the same Conda cases and shared-label files. Their private Nix stores assigned different provider hashes and agreed on registration in each case. The clean build also elaborated the migrated original-only fitting theorem. [Build from pinned sources](build_shared.py)


## Which prior bindings still win?

At `7670e2ba7` the ordinary row constructor takes a third source of table bytes. A fitting opposite-mode spelling uses the original path index. The existing assignment then solves the new tag, index and retained rows. `prior-bindings.py` extracts the two former alternatives verbatim from `88c50dad0` and proves equality of the entire optional row input for every source, request and role, with the same imported readers. The previous first *qualified* plan wins before the added alternative. A NEEDED or SONAME request cannot enter that alternative. Path qualification now also interprets both resolution-note views. A previous placement which created a cache can give way to one that preserves absence. [All-input comparison](prior-bindings.py) · [Ordinary binding and cache guarantee](../../../../theory/ElfTheory/Addition.lean) · [Mapped-note consumer](original-conversion.py)

The opposite-mode source theorem constructs the fresh table election and spelling assignment from the original common table, path slot, unchanged original operands and retained name footprints. Public conversion still requires the other original subscribers, the staged startup permission and row publication in `Addition.Source`. The source geometry alone does not establish those last conditions. [Original binding implication](../ConversionBinding.lean) · [Individual qualification steps](ConversionGates.lean)

Run the comparison with `python3 research/compact-editor/bounded-spelling-roots/mode/prior-bindings.py` after building the theory with its pinned SDK. The temporary comparison module is removed after kernel checking.
