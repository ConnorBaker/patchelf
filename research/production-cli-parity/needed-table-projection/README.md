# Read the ELF tables directly for dependency replacement

The production NEEDED substitution reads an ELF header, its program table and its section table to elect runtime and linked-section dependencies. The previous selector materialized a file-sized zero buffer through a boxed array, copied these three slices into it, and then read them back through the full-file interpreter. A dependency request on a 7,845,048-byte executable paid for those unused bytes even when its changed words already fit in place. [Earlier sparse writer measurements](../after-runpath-frontier/sparse-stored-needed/README.md) · [Historical selector in the comparison](CheckTables.lean)

The dense and projected callers now share the executable `viewTables` and `backingWith` interpretations. The full-file caller supplies schema fields at absolute offsets. The NEEDED selector supplies the same reads relative to its fetched table starts. Both judge file extents against the original file size, retain absolute section/segment coordinates, and count the same covering LOADs. Only the buffers supplied to the field readers change. The selector performs the same header, program-table and section-table queries in the same order. Its dependency and version-name queries still fetch the actual file. [Class reader](../../../lean/Patchelf/Elf/ClassView.lean) · [LOAD selection](../../../lean/Patchelf/Elf/ClassPlacement.lean) · [Production NEEDED selector](../../../lean/Patchelf/Elf/StoredNeeded.lean)

## Semantics and proof limits

* For arbitrary byte arrays, `preserves_view` and `preserves_backing` compare the exact dense definitions at product `87ac76c` with the retained full-file entry points by reflexivity. This includes errors, their order and the handling of overlapping or absent LOADs. [Definition snapshots and proofs](CheckTables.lean)
* For any class, byte order and schema, `selected_row` proves that each selected callback field in a complete table slice has its actual full-file value. It uses the real field-location and byte-significance functions. Table fit and the finite row index are source resources. [Field theorem](TableProjection.lean)
* Production's existing `Q.replay` and useful-source proof apply to the new selector through its actual fetches. The migrated NEEDED selector supports ELF64 little endian. The nine finite comparisons include every selected site, both full original string pools of each site, the ordered trace and the exact error text. They cover native `true`, `apt`, `python3.12`, a truncated header/table, table overlap, a program table at the ELF header, and unsupported class or byte order. Universal old-vs-new trace equality for arbitrary malformed files remains unproved. [Comparison entry](CheckTables.lean) · [Case outcomes](selector-results.json)

The full-file wrappers reduce to their previous definitions. Existing proof scripts that explicitly unfold the old entry point once can also need to unfold its new helper. We checked this for `VerdefSelect`, `PoolRead` and `StagedView` with the corresponding extra `unfold view viewTables` or `unfold View.backing View.backingWith`. These individual compatibility compiles used the available research imports. Whole-graph verification belongs to the source-pinned joint proof transport.

## Measured effect on the stock command

The measured source is joint production `5318f528a7b2129a054d8ecabc9c42eb744eb044`. The request swaps `libm.so.6` and `libz.so.1` in one invocation of `--replace-needed` on the installed Python executable. The comparator compiles two versions of `StoredNeeded` with the same Lake setup and compiler flags. It snapshots the other package object files once and relinks each stock executable. Relinking the projected variant reproduced the authoritative CLI byte for byte (SHA-256 `bad32d0342284861a7c35d949e7344fe83d74368e92bed554865040e8ddd5cac`). Each of the eight executions gives output `33a50f5e1aea9bd40cc1c0578470372c746e791c24411544e3f4da5a5eb6350c`. An independent readelf observation checks the complete ordered DT_NEEDED list after the exchange. The source remains byte-identical. [Replay](compare_cli.py) · [Raw observations and link bindings](cli-results.json)

| Peak process memory, KiB | Former file-sized reconstruction | Projected table reads |
| --- | ---: | ---: |
| Isolated selection, three runs | 83,936 / 83,928 / 83,924 | 14,296 / 14,296 / 14,296 |
| Stock swap, matched relinks, three runs | 166,408 / 166,408 / 166,508 | 116,496 / 116,520 / 116,636 |

The stock executable also parses, checks and writes the whole output. Its observed peak savings here are about 49 MiB, compared with about 68 MiB at selection alone. The identical projected executable at its separately frozen original path reached 105,724 and 105,720 KiB. Process RSS varies even for identical executable bytes. The small interleaved run supports a memory improvement on this request. Its wall-time readings do not establish a speedup. [Selector observations](selector-results.json) · [Public runs](cli-results.json)

The shared production reader change `2411761` adds 24 and removes 13 physical lines across two source files. This comparison also charges the actual caller changes, proof and test support. The new coordinate transport is a bounded evidence artifact. The command-line result exercises actual NEEDED substitution and its retained reads; it does not certify the rest of ELF or the whole port's concision.

## Replay

Use a native GNU/Linux host with Lean 4.29.1, GNU time and readelf. Provide a complete source-consistent build at the measured commit. The scripts use its generated Lake compiler and linker recipes. The source, binaries and result directories must be distinct. The exact ordinary fixtures and expected hashes are in the result files.

```sh
python3 build_probe.py --project "$PROJECT/lean" --lean "$SDK/bin/lean" --result "$WORK/probe"
python3 selector_profile.py --probe "$WORK/probe/check-tables" --result "$WORK/selector" \
  --true /usr/bin/true --apt /usr/bin/apt --python /usr/bin/python3.12
python3 compare_cli.py --project "$PROJECT/lean" --lean "$SDK/bin/lean" \
  --binary "$PROJECT/lean/.lake/build/bin/patchelf" --historical CheckTables.lean \
  --result "$WORK/cli" --input /usr/bin/python3.12
```

The first exploratory relink omitted the Lake module setup and failed at link time. A second used a different C basename and produced a distinct projected executable despite identical generated C. The reported stock comparison preserves both package setup and the generated C basename, and checks the entire projected executable digest before sampling.
