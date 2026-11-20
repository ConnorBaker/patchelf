# One vacant-span search for the packaging RUNPATH sequence

A stored reference and a new reference both append one RUNPATH row. The reference denotes the requested text at its selected string-pool index. The denotation observes that text and the retained dynamic, symbol, relocation, eager version-index and GNU version information from the reopened bytes. The physical difference is confined to each insertion's write set. Reusing text writes the row. Placing text also writes the selected vacant span. Both already supply the same proof inputs for deleting the new row. [Source contract and two constructors](sources/PackagingAppend.lean) · [Prior adaptive caller](../adaptive-packaging-runpath/README.md)

The new caller captures the source relocation plan, symbol context and GNU version data once at the pool-choice level. It first attempts the stored reference. Upon refusal it runs one vacant-span search, which tries the fixed tail first, then each source offset in order. Rehome continues to use its existing source qualification and realization. The public sequence invokes the standalone remover on the actual middle file. Typed result fields establish the same requested and retained reads on the source, middle and output. A fresh current-file election remains part of deletion. Lower readers and rehome can still inspect the source again. [Caller](sources/PackagingAppend.lean) · [Executable entry point](sources/PackagingAppendMain.lean)

For every independently useful original source, request and resources, the operation succeeds. The old and new independent usefulness predicates are equivalent in *both* directions. In particular, the fixed-tail source resources provide a witness at precisely the old pool index for the general search. The comparison carefully relates the old semantic symbol-pool coordinates to those in the actual dynamic payload before transferring write checks. The converse reuses the old interior or stored witness. The proof examines no future target. Neither this logical domain equivalence nor the five timings proves equality of the two programs' entire `Except` results. The new refusal text combines stored/vacant handling. [Public useful-success theorem](sources/PackagingAppendUseful.lean) · [Domain equivalence](comparison/AppendDomain.lean) · [Fixed-tail source embedding](comparison/TailAdmission.lean)

A comparison that retained the two original operations and specialized both to their shared source reads produced all-input equality including every error string, exact buffers and policy. It adds 116 physical lines to the old source cone. The selected candidate instead removes the separate fixed-fresh scan and the two higher-level proof paths for completing an append. The deployed CLI reaches 413 Lean modules and 34,687 physical lines, a reduction of 327 lines and five modules from the matched 418-module, 35,014-line baseline. Both counts include the public useful proof. Old experimental source remains in the research collection. This is a measured reduction in one caller. [Exact all-input comparison](comparison/SharedAdaptive.lean) · [Compiler-derived source accounting and pins](verification.json)

## Executable and CPU controls

A single Lean interpreter process per input ran the old and new functions four times each, using the same decoded input-file bytes and alternating ABBA/ABBA order. Inputs were read again before each call. Measurements bracket the public pure command; materialization of full output for the hash printed in the timing log follows the stop timer. Labels 0 and 1 denote old and new. Linux process CPU time comes from ticks in `/proc/self/stat` (10 ms). This is a shared host under concurrent builds. The five small samples do not establish overall speed or native CLI ratios. Refusal had a different message; every accepted pair printed the same policy and middle/output hashes. Independent product replay should compare full files and run the separate enrolled observers. [Timing driver](comparison/CompareFinal.lean) · [Raw samples](samples/) · [Summary](samples/summary.json)

| Input | Request | Result | Old/new median process CPU ms |
| --- | --- | --- | ---: |
| Bluetooth executable | `libc.so.6` | Stored | 1105 / 925 |
| APT executable | `$ORIGIN/lib` | Fixed tail | 555 / 450 |
| GLIBC version-name alias | `$ORIGIN/lib` | Interior after conflicting tail | 650 / 465 |
| Original no-spare fixture | `shared` | Rehome | 1980 / 1905 |
| Unsupported relocation type | `$ORIGIN/lib` | Both refused | 170 / 140 |

The four new public leaves compile with 200,000 heartbeats and 114 owned declarations using the three standard axioms. Their compiler-reported transitive project dependencies bind to the verified 429-module adaptive parent. That parent is source-specific. The full closure was not rebuilt from zero for this comparison. Build the documented parent first, then use its project-import directory and pinned SDK/mathlib:

```sh
python3 verify.py --lake "$LAKE" --mathlib "$MATHLIB" --imports "$PARENT/imports" --output "$NEW_OUT"
LEAN_PATH="$NEW_OUT:$PARENT/imports" "$LAKE" env lean --run "$PACKET/sources/PackagingAppendMain.lean" \
  "$INPUT" '$ORIGIN/lib' "$MIDDLE" "$OUTPUT"
```

Run the final command from the mathlib project. The comparison proofs live outside the deployed import cone. This is research on the bounded AArch64 profile. Production retirement, full ABI validity, native loader equivalence and whole-port concision remain open. [Parent build and fixture instructions](../adaptive-packaging-runpath/README.md).

### Success and observation equivalence for every input

Subsequent comparison proofs reflect a success of either *actual* public command into its independent source usefulness predicate. Combining those reflections with the source-domain equivalence proves that the old command returns success exactly when the new command returns success, for every input buffer and request. A success of either command also determines the same five-observation tuple on each middle file and each final file: the path/nonpath and declared-symbol interpretation, runtime-selected relocation geometry and rows, ABI name queries, GNU version needs/definitions, and eager version indices. The proof compares each file’s actual byte-rooted reader and uses deterministic source readings to identify retained values. It needs no common physical layout and makes no claim about all failure messages or all output bytes. [Operational equivalence and reader law](comparison/ReflectAppend.lean)

The public result also establishes **successful** readings for all five observers on the source, middle and removed files. Geometry cannot be a shared error at this boundary: successful name or eager-version reading already forces the same runtime capture to succeed. The additive paired theorem returns shared successful values for all five readers on both middle files and both removed files. It changes no source condition or executable. [Success witnesses and portable proof](comparison/common-success/README.md).

The source-domain bridges take 81 physical Lean lines and this operational/observer comparison adds 181. The exact-error competing implementation adds 116. The timing driver is another 31. These comparison costs are separate from the 245 new public implementation, usefulness and CLI lines. Keeping historical sources and all comparisons enlarges the research collection. The measured 327-line saving applies to the deployed caller’s transitive Lean source cone.

A separate root replay exercised a present empty request on the original `ca9b2074` apt fixture. `PackagingAppendMain` selected stored/fixed-tail. GNU readelf found 33 active entries including a RUNPATH with empty value in the middle file (SHA-256 `b06f7b68c00f5a95ecac7713c5ab0c0fc353264688be991015441f929254999e`). The separately reopened removal produced 32 entries with no path tag and SHA-256 equal to the source. [Previous caller and literal request](../adaptive-packaging-runpath/evidence/present-empty.json).

A further 37-line comparison proves a physical policy property directly against the actual search. Given an admissible plan at the fixed tail, the chooser returns that exact plan before examining interior candidates. With the old fixed-tail resources, the resulting target is definitionally the same buffer as the old realization. This is stronger than equality of the retained observations for that placement. [Tail priority and realization](comparison/TailPriority.lean)
