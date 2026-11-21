# Two architectures in one command proof

The MIPS grouped command and the ordinary i386 SET command share the actual flag grammar, its filename conditions and the IO action that reads the input and publishes the output. A single client supplies the same filename and operand witness to both original-source results. Given successful independent qualifications, it obtains the MIPS process action in either argv order and the i386 process action for its qualified bytes. Each conclusion uses the real Main, including its existing file and diagnostic effects. No shipping source or native artifact changes. [Checked client](source/PackageCommands.lean)

The separate 0834265e closures contained five overlapping module names with incompatible compiler inputs. Four contained different source. The fifth, GroupOrder, had identical source and olean but imported a different ParsedSecond. Merely loading both archived oleans and asking Lean to print the two theorem types succeeded in either search order. Replaying their kernels exposed the conflict. Putting the i386 modules first hid the MIPS runOne constant. Reversing the order hid the i386 runOne. Re-elaborating each affected original source against the other family confirmed both failures. [i386-first kernel](bad-kernel-GroupMain.log) · [MIPS-first kernel](bad-kernel-Standalone.log) · [Recursive source and import comparison](cross.json)

One copy of the i386 parser, argument-order proof, filename predicate and runOne action now serves both. The MIPS-only run_single theorem continues to use its original statement and proof. A transparent alias exports the old filename constructor and recursors from the single shared structure. Dot projections on a filename witness still work. Fully qualified projection names now use ClassLiteral.Names. Exporting those field names too broke the existing dot-notation proof because Lean selected an alias without the expected receiver type. The source-level public names GroupDispatch.source_main and OrdinaryI386.standalone remain available. This replaces four duplicate source variants and the second import binding of GroupOrder. [MIPS syntax](source/LiteralArgs.lean) · [MIPS corollary](source/ModeLiteralRun.lean) · [MIPS entry point](source/GroupMain.lean)

| Complete closure | Modules | Source lines | Nonblank | Direct project imports |
|---|---:|---:|---:|---:|
| MIPS | 227 | 38,062 | 34,314 | 485 |
| i386 | 198 | 36,566 | 32,922 | 430 |
| twoEndpoints | 266 | 40,255 | 36,365 | 563 |
| singleClient | 267 | 40,273 | 36,380 | 565 |
| fullLibraryAndEndpoints | 278 | 45,510 | 41,199 | 643 |
| fullLibraryAndClient | 279 | 45,528 | 41,214 | 645 |

The two historical reports total 435 modules and 79,863 lines if added without accounting for shared code. Deduplicating identical full compiler bindings leaves 282 modules and 45,722 lines across both prior graphs, including the library. Comparing only source digests would count 281 because of GroupOrder. The installed Lean product and existing i386 proof are byte-identical inputs throughout. The standalone i386 closure is unchanged. The MIPS-only closure grows by twenty lines because it imports the shared literal helpers. With the library, both endpoints and the 18-line client included, the shared graph removes 194 source lines relative to the two independently bound graphs. The full comparison charges those imports and the new client. [Closure census](cost.json) · [All compiled bindings](bindings.json.gz)

The independent normal native manifest agrees on the transitive import set of all 155 modules and the source of all 153 tracked product modules. The IR hashes agree on all 153 recorded imported IRs, comprising 151 project modules and the two external Cli modules. The manifest omits the root IRs for Patchelf and Patchelf.Main. Its separate Lake compilation produced different olean hashes than the direct Lean proof builds. The native SHA-256 is b1da182d50ac4535a5de7e14daafa8b85e245e85dc7bd758a94c09e69a4912a8. [Native and public membership comparison](cross.json) · [Three input ledgers](inputs.json)

For replay, supply the verified 210-module i386/library tier and the 83 MIPS proof modules from the original 225-module tier. The 142 common product dependencies can come from the i386 tier. The script verifies the input digests, checks the source and every direct compiler edge in the unified graph, and kernel-checks seven modules including both endpoints and the consuming client. Its temporary directory is removed on exit.

    python3 replay.py --repo /path/to/patchelf --i386 /path/to/i386-tier --mips /path/to/mips-tier --sdk-bin /path/to/lean-4.29.1/bin
    python3 counts.py

[The shared caller on 12b5c9f2](on-12b5/README.md) checks the same two external source-to-command contracts on the optional-name product.

[The common client and standalone MIPS file theorem on the shared EOF layout](on-ad5f/README.md) checks all three original-source contracts on the same product.
