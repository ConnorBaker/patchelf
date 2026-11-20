# What the ordinary validator observes about a string pool

The experiment compares the real AArch64 normal flag evaluator on production 224fda7e and one captured development build of the pool-qualified validator. [The original stored-path theorem](../native-public-9796/README.md) identifies the actual decoded target with the original file model plus its new DYNAMIC row. That model has a RUNPATH index. To establish the string it denotes requires reading the pool its consumer elects.

[PoolExtentLaw.lean](PoolExtentLaw.lean) proves that the new actual validator yields exactly the same success or error on a fixed decoded file when either explicit pool is replaced by arbitrary bytes of the same length. The proof compiles against the captured validator with Lean 4.29.1, warnings as errors and its default heartbeat limit. Its axioms are propext and Quot.sound. All geometry, table checks and other string tables remain part of the fixed decoded file. Pool contents through the first NUL and the order of tagged strings must come from the independently elected reader. Bounds alone cannot establish them.

| Single edit to the source | Production 224fda7e | Captured pool-qualified evaluator |
| --- | --- | --- |
| Named decoy has 1518 bytes | Original parse refuses although apt runs | Writes requested RUNPATH. All six old dependencies and 55 DYNSYM names agree. |
| Named decoy has 1519 bytes | apt runs but a bounded runtime read of the resulting RUNPATH fails | Runtime and numeric section link return the requested text. |
| Decoy length 1540 or 1541 | At 1540 the section shrinks to 528 bytes while the program still declares 592 | Both views stay at 592. Repeating the set leaves every file byte unchanged. |
| Additional zero-length PROGBITS point at 65007 or 65008 | Both sets return success. At 65007 the output apt exits 127 and its bounded RUNPATH is empty. | The 65007 set refuses with the output sentinel intact. The 65008 output runs apt and retains the original nonpath references and symbol names. |
| Additional SHT_DYNAMIC or DYNSYM with the same coordinates | Each original apt runs and each set refuses | Both refuse. An identity request with duplicate DYNAMIC also refuses. |
| DT_STRSZ ends just before or just after the requested string's terminating NUL, with the linked section still larger | Both sets return success | Both refuse because this stored family requires equal extents. One-byte NUL inclusion alone does not qualify the second source. |
| Remove PT_DYNAMIC but retain SHT_DYNAMIC and its numeric link | Set returns success; the section-linked path loses its initial G | Same incorrect success. Swapping the two section names so the writer uses the linked pool restores the complete section-linked spelling. |

The ET_DYN file lacking PT_DYNAMIC tests the section reader only. The other apt fixtures execute under the local AArch64 kernel. On the decoy inputs of sizes 1518, 1519 and 1540, the captured setter succeeds, but its ordinary getter and removal on the emitted bytes refuse. At 1541 the ordinary removal succeeds and the getter still refuses. These commands exercise different elections. The separate section-only st_name=0 case permits absent names by the ELF ABI. An empty string section cannot serve a nonzero name reference. The original native predicate requiring zero to be strictly below the table length rejects some legitimate nameless rows.

[baseline224.json](baseline224.json) and [trial.json](trial.json) record statuses, diagnostics, hashes, first-NUL reads, preserved observations and the output execution. [paired-draft.json](paired-draft.json) records the two file-only and two existing-path controls. The draft VM runs the real runFlags entry point. Its source diff SHA-256 is 0efd8f918076488f403227be8334976d3f75684379811ca11c5c867574384183 against 224fda7e. These results describe that captured build. Any successor needs its own replay.

Generate the original 1541 input with [the earlier fixture generator](../native-section-separation/grid.py). Its expected SHA-256 is dcfc793f4638d33940258b2de02777bc231b33cb6befafa0e12dbeb09333f8ac. Run the following with an empty existing WORK directory and an absolute path to the evaluator.

```sh
python3 probe.py --root "$WORK" --source "$DECOY1541" --label actual --cli "$PATCHELF"
python3 roles.py "$WORK/actual"
LEAN_PATH="$PRODUCTION_LIB" lean -DwarningAsError=true -o PoolExtentLaw.olean PoolExtentLaw.lean
```

## Independent replay of bb976801

The frozen successor now corroborates the section's own numeric link even without PT_DYNAMIC. The paired file-only source with a decoy refuses while preserving the output sentinel. Giving the two tables their proper names yields the complete section-linked spelling. The successor also applies pool-qualified validation to standalone removal. On all four 1518/1519/1540/1541 inputs, ordinary set produces the complete linked and runtime spelling, repeat is byte-identical, and fresh removal drops it. Both output files execute apt. The six bounded dependency spellings and 55 symbol names survive every operation. The ordinary getter still returns an inconsistent-link error on these files. This is an unresolved public read/write discrepancy. [Final 14-source replay](final.json) · [Section-only and identity controls](paired-final.json)

Matching the linked section size to DT_STRSZ isolates the NUL boundary. All other original bytes, including the requested text, are identical. With a 1554-byte extent the final letter is backed and the NUL is outside. With 1555 bytes the NUL is included. Both original files run apt. Only the second accepts this stored edit. Its bounded runtime read gives the requested path and the output runs apt. [Matched original-source and emitted readings](nul-final.json)

The frozen-source [kernel proof](PoolExtentLaw.lean) now factors the entire ordinary validator's success and error values. For a fixed decoded file and both elected pools, its answer is exactly the structural validator with no pool-index checks if both original pool-index predicates hold, and isValidFailed otherwise. The corollary for arbitrary equal-length pool bytes follows in two proof lines. The empty options appear only on the structural side of the equality. The executable caller still checks the source and emitted file with the elected tables. Both proofs use only propext and Quot.sound. [Source and artifact pins](final-pins.json)

These independent checks used the author's complete final library build and exercised its real runFlags interpreter in separate processes. Native execution refers to the emitted AArch64 apt files. No new native Lean binary or project-wide rebuild was required. After running the commands above against the frozen evaluator, the following commands reproduce the additional first-NUL and section-only controls and the merged summary.

```sh
python3 paired.py "$WORK/actual" "$PATCHELF"
python3 nul.py "$WORK/actual" "$PATCHELF"
python3 summary.py "$WORK/actual"
```
