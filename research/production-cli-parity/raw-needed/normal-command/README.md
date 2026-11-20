# Source-qualified normal raw NEEDED commands

The actual normal `main` and `runFlags` add/remove handlers now consume the [source-qualified shared core](../source-useful/README.md) on a bounded foreign, non-MIPS profile. This package adds no production code. The current rebind is **4632802d**. Production **5dfb78bf** and the MIPS-dispatch successor **41e772d7** remain source-pinned baselines; these source conditions independently exclude MIPS.

`qualifyAdd` and `qualifyRemove` combine the original core qualification with the existing source `noRuntimeCache` reader and a licence preserving its captured reads. The emitted cache reading follows from that reader's replay law and the actual shared emitter. No emitted-file checker success is assumed. The handler's independent MIPS check is discharged from the original machine field. There is no relocation gate on this solitary foreign NEEDED branch; this proof does not invent one.

`useful_add_command` and `useful_remove_command` derive the actual `runFlags` action. `add_main` and `remove_main` additionally derive the real executable dispatcher. The conclusions retain actual raw operand resolution, environment/debug operations, input reading, `publishFlagFile`, writes, chmod and exception behavior. The actual operand resolver must supply the qualified request, and a successful input-file read must supply the qualified ELF bytes. Filesystem success is not promised: the theorem identifies the existing publication action, including its failures. `add_observations` and `remove_observations` establish both freshly header-rooted linked and runtime ordered string meanings on the emitted bytes.

Counted operands remain bytes. Embedded-NUL addition takes the existing allocation fallback and is outside the stored-add theorem. Counted removal compares the whole byte request. `remove_noop_command` derives its identity publication from the original plan and unchanged string action, without adding cache absence as a condition on unchanged bytes.

| Verified result | Scope |
| --- | --- |
| Source qualification, each production cut | Six stored adds, four changed removals and six counted-NUL identities on real ARM32 and s390 package inputs |
| Normal commands, each exact executable | 24 direct-argv/count-file cases; raw FF differs from actual UTF-8 U+FFFD; empty and counted-NUL operands are exercised |
| Counted-NUL addition on these inputs | Both actual core and normal command refuse before output; this is a finite fallback refusal, not a useful-success theorem |
| 41e joint import | MIPS `Certify` and these normal public theorems jointly imported successfully; the MIPS operation has its own source contract |

Every successful native output matches the actual shared core byte for byte; inputs remain unchanged. The native records preserve literal operand bytes, executable and output hashes, exit statuses and refusals. These foreign files were not executed as native host applications here. Existing guest results belong to the core package. The retained observation is ordered dynamic string references, not complete ELF validity, symbol/version/relocation preservation or loader behavior.

## Interpreter successor: unchanged source conditions

All seven proof sources compile unchanged on **4632802d23449d8d78ab61face66d1e077da5ae4**, against the shared core owner's consistently rebuilt dependencies. The new payload guard is inside `View.setInterpreter`; these solitary NEEDED requests carry no interpreter operand, so both add and remove keep their original dispatch and publication paths. No new source condition was added. This does not extend the theorem to combined interpreter/NEEDED edits.

All sixteen source-qualification results and all twenty-four normal-command case records are identical to 41e, including exact emitted bytes, raw-versus-UTF8 distinction, counted identities and both allocation-fallback refusals. Only executable provenance differs. The seven standard-axiom public proofs and 1,145 copied coherent donor members are checked in [the 463 receipt](evidence/463/verification.json); [the source delta](evidence/463/source-delta.json) records the production changes. No production compilation or broad suite was repeated by this lane.

## Source cost and trust

The seven new normal-command proof modules total **472 physical / 427 nonblank lines** on 5df and **475 / 430** on both 41e and 463. The extra three lines adapt source machine exclusion to the new MIPS dispatch. The actual compiler-derived `MainNeeded` cone is:

| Cut | Production | Research, including the seven shared core modules | Project total | External Cli, separate |
| --- | --- | --- | --- | --- |
| 5df | 90 modules, 26,284 / 23,529 lines | 14 modules, 1,204 / 1,086 | 104 modules, 27,488 / 24,615 | 2 modules, 1,778 / 1,604 |
| 41e | 90 modules, 26,344 / 23,582 lines | 14 modules, 1,207 / 1,089 | 104 modules, 27,551 / 24,671 | 2 modules, 1,778 / 1,604 |
| 463 | 90 modules, 26,437 / 23,667 lines | 14 modules, 1,207 / 1,089 | 104 modules, 27,644 / 24,756 | 2 modules, 1,778 / 1,604 |

Counts are physical/nonblank source lines, include actual compiler meta dependencies, and exclude the standard library. They are not executable sizes or savings. The five-layer normal bridge adds coverage; no production source is retired. `CoreOutputs.lean`, `QualifyNormal.lean` and Python replay/counting support are separate inventory items in `MANIFEST.json`.

Both seven-module builds are fresh on complete, consistently rebound core/production import roots. The copied donor members are rehashed in each verification receipt. The public command and main audits report only `propext`, `Classical.choice` and `Quot.sound`. This is an incremental extension, not a cold rebuild of all production dependencies. Source hashes, compiler dependency rosters and exact source-specific evidence are under [evidence](evidence/).

## Replay

First run the core package's explicit-path replay on the selected exact production source. Its output contains a complete coherent `imports` directory and the two prepared input files. Then:

```sh
python3 replay.py --variant 5df \
  --sdk /path/to/lean-4.29.1-linux_aarch64 \
  --production /path/to/exact5df/lean \
  --core-imports /path/to/core-replay/imports \
  --candidate /path/to/exact5df/patchelf \
  --arm-prepared /path/to/core-replay/arm-prepared.so \
  --s390-prepared /path/to/core-replay/s390x-prepared.so \
  --out /new/normal-replay
```

For 41e or 463, use `--variant 41e` or `--variant 463`, the corresponding exact source/executable and a core replay rebound to that production. The three changed proof sources in `joint-41e` replace their 5df counterparts for both successors. The replay checks source and executable pins, copies the coherent root, builds the seven new proof modules, runs all sixteen source qualifications and compares all twenty-four real normal commands. No binaries or private temporary paths are required by the package.

During development, the first output-driver invocation failed to parse before executing commands. A subsequent overly broad driver attempted the excluded counted-NUL fallback as a successful case; its actual core refusal corrected that expectation. Neither attempt supplied accepted evidence. An initially considered import order would have shadowed final production with the older core snapshot; it was caught before acceptance and replaced by a complete coherent final root. Earlier temporary logs remain separate; published receipts describe the successful frozen runs.
