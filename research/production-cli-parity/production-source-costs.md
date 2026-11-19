Production source comparison from exact Git blobs

| Revision | Production Lean library/executable files | Physical / nonblank | Actual Patchelf.Main project cone | Physical / nonblank |
| --- | ---: | ---: | ---: | ---: |
| Original user branch82271d0 |58|24988 /22636|47|19496 /17546|
| Mechanical rebase994e9c1 |58|24988 /22636|47|19496 /17546|
| Research checkpoint1de6e3c |58|24988 /22636|47|19496 /17546|
| Last codece64dc3 |82|28431 /25779|70|22820 /20584|

The first three revisions have byte-identical tracked lean/ source inventories. From82271d0 toce64dc3, the production Lean inventory grows24 files,3443 physical and3143 nonblank lines; the actual executable import cone grows23 files,3324 physical and3038 nonblank lines. These are source counts with runtime and proofs mixed, not compiled size, runtime work or a proof-coverage measure. Inventory includes Patchelf.lean and Patchelf/**/*.lean except the explicitly named SpliceSimprocTest.lean; that test remains separately charged. Main closure is computed from actual comment-stripped imports, including public imports, resolved against exact snapshot Lean module names. External Cli/Lean/Std source is excluded and every external imported module is listed.

Separately,ce64dc3 has84 test/fixture files6555/5720,3 documentation files2660/2357,4 configuration files36/32,one verification driver2/2 and one local FFI C file9/8. Original82271d0 has58 test/fixture files4116/3395,3 docs2524/2234,4 config35/32,one verification driver2/2 and no local FFI file. The local FFI is ffi/posix.c, selected by the Lake external-library target; ResolutionCacheIO contains the actual patchelf_posix_access extern declaration. It is not hidden in a Lean-only runtime count. Exact filenames, byte lengths, Git blob IDs, SHA256 hashes, exclusions and per-file classification appear in production-source-costs.json. Tracked research outside lean/ and worktree/untracked prototypes are excluded explicitly, rather than counted as production.

For context, the distinct formal313 research catalogue is27337/25166, with UsefulInsertion's actual268-module cone25041/22989, executable source-qualified witness278-module cone25534/23446 and normal typed CLI113-module cone13402/12042. This comparison does not establish feature parity or concision: that research endpoint proves bounded pathless-source Some insertion, while production dispatches a broader operation/format family and contains a different proof mix. No runtime/production code is retired by these measurements. No compilation, binary-size or performance result was produced by this source-only audit.

Reproduce the exact Git-blob ledger with python3 production-source-costs.py; it reads the four recorded revisions in this repository and writes its private output under /tmp/patchelf-production-cost-20261119. Line counts use splitlines(), with nonblank defined by byte-line strip(). No working-tree sources enter the measurements.
