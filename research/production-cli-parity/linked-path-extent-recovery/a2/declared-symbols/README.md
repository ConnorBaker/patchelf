# Declared symbol names during standalone RUNPATH removal

On AArch64 Linux with glibc and 4 KiB pages, both 8d249626 and a2ff2ebd successfully remove RUNPATH from a DSO whose symbol at ordinal one changes name from `ion.so.1` to `l-observed-version.so.1`. The public command removes the path and keeps the surviving dynamic string references. The symbol's original name index shares four bytes with the leading RUNPATH tag (29). Stable row removal places the SONAME tag (14) in that cell. A native client calls dlopen and dlinfo on each original and emitted file, checks the actual SysV hash count of two and the all-zero reserved symbol, and resolves ordinal one's name using the loaded dynamic tables. This tests an in-process declared-name consumer. Exported lookup, executable startup and relocation effects require separate observations.

| Source intervention | Original → emitted loaded name | Emitted section name |
| --- | --- | --- |
| Direct mapped scalar alias | ion.so.1 → l-observed-version.so.1 | stub |
| Shift by four bytes or one full symbol | NoName → NoName | stub |
| Different indices with the same spelling | X → X, or present empty → present empty | stub |
| Later one-byte LOAD with same page origin | stub → stub | stub |
| Same declaration with a different page origin | ion.so.1 → l-observed-version.so.1 | stub |

The last two interventions are repeated with every LOAD congruent modulo 64 KiB. The two shadow forms expose the same error in the existing preferred writer as in RuntimePathStop. Plain public output is byte-identical to the older editor on all four page controls. Adding `--print-os-abi` to the removal reaches the alternative writer and reproduces its exact emitted file on all nine originals. The older nominally corroborated StoredRunpath reader admits all four page cases and resolves ordinal one as `stub` before and after. The page-aware reader instead uses the existing phtWorlds, mappedDynamic, runtimeOrigin and mappedPool, then calls the same StoredRunpath.names. All five modeled page sizes from 4 to 64 KiB discriminate the 64 KiB-congruent pair. The actual host executes the 4 KiB world.

For each source, independently advancing the linked and runtime DYNAMIC declarations one record (16 bytes) and shortening their extents leaves the original name bytes in place. The fixture's public path query returns absence, dlopen reports the original ordinal and spelling, and a fresh ordinary removal returns the complete file unchanged. This witnesses feasibility on these leading-row inputs. Other clients can observe the original table address or segment metadata.

[NameFrame.lean](NameFrame.lean) proves the actual declared-name reader returns the same result when its symbol count and each resolved name agree, including the distinction between NoName and a nonzero index spelling the empty string. A sufficient source resource is to keep the original ordinal count, name-word reads and pool lookups through the first NUL under each elected interpretation. The caller must also establish that the emitted selectors choose those supported readings. The local theorem does not establish that election, the actual writer's acceptance, or any stronger symbol-field effect. Comparing all bytes of a symbol row or pinning its raw name index excludes feasible equal-spelling controls.

## Replay

Use native AArch64 Linux/glibc (4 KiB), GNU as/ld, cc, the exact source-bound 4.29.1 Lean library and the two normal editors. Start with a new output directory. The assembly and typed reader sources are included. The runner compiles the DSO and native client and checks all native, pure, public, alternate and reader comparisons before writing the report. No project compilation is required.

```sh
python3 replay.py --work "$NEW_WORK" --editor "$A2_EXECUTABLE" --prior "$PREVIOUS_8D_EXECUTABLE" \
  --lean "$SDK/bin/lean" --library "$A2_CHECKOUT/lean"
```

[The actual replay](result.json) records both editor hashes, the reference DSO hash, every generated original and output digest, each process reading and every per-world result. [fixtures.py](fixtures.py) constructs the inputs. [advance.py](advance.py) implements only the independent leading-row witness.
