# Fresh SONAME allocation on the frozen foreign-class command

The public theorem `Patchelf.Research.FreshSoname.command_useful` derives a successful production `setClassSoname src text 4096 false` from the executable source condition `(readPublishing src text).isOk = true`. The two original roles return the same ordered string declarations. Both output roles return the requested ordered declarations. The actual relocation-retention check succeeds. Independent linked and runtime version-definition readers reopen the original and emitted bytes, retaining the same record bytes and decoded names. The runtime reader uses the extent derived from this source family. For the ordinary command the conclusion is an equality of IO actions, given the raw operand resolution, named literal destination and reached input-file read. Publication retains ordinary IO errors and effects. [Public source](FreshCommand.lean)

The source family requires a foreign-class ET_DYN with an existing last SONAME, an entirely new visible spelling, common original table and string-pool owners, backing for pool allocation without shifting the file, licensed metadata assignments, readable version records and names, and clearance for the retained relocation and cache reads. These are sufficient conditions for the selected production branch. The finite cases exercise ARMhf and s390x. The proof's request and retained observations have narrower scope than general dynamic-loader equivalence. [Source closure](sources.tar.gz) · [Command and input controls](../fresh-allocation-controls/README.md)

## Measured closure

A single clean Lean 4.29.1 build compiled every research module consumed by the public theorem against production commit `cce725c43eee49df94334af6e4cbfd08a6ac00fe` and Cli commit `7802da01beb530bf051ab657443f9cd9bc3e1a29`. The build used one isolated research object root, zero prebuilt research objects, warnings as errors and a 200,000-heartbeat limit. The final command uses the byte-output publication theorem. All 88 production/Cli source blobs matched their Git pins. Their sources, object hashes, dependency lists and counts matched the frozen stored public study. A recursive `lean --deps` census included meta imports and counted each shared module once. SDK imports are excluded. [Module bindings and import graph](bindings.json.gz) · [Production provenance](../cce-independent-provenance/README.md)

| Ownership | Modules | Physical lines | Nonblank |
|---|---:|---:|---:|
| Research | 51 | 4,003 | 3,666 |
| Production | 86 | 25,335 | 22,694 |
| Cli | 2 | 1,778 | 1,604 |
| Total | 139 | 31,116 | 27,964 |

The census has 2,582 ordered transitive dependency pairs. The source archive includes each research module as a relative module path. The separately readable public theorem is an identical copy of its archive entry. Audit and file-based controls are outside the theorem's import cone. The full declaration audit checks every owned declaration in the compiled environment against `propext`, `Classical.choice` and `Quot.sound`. [Audit](Audit.lean) · [Audit result](audit.txt)

## Replay

Use the built production checkout from the provenance study and its Lean 4.29.1 SDK. The sibling control generator was published at `a4c2818197c263b4946b042bbbb687e7571229f0`. It runs ten normal commands and produces the tab-separated table. Supply the generated table to reopen its outputs with the freshly compiled readers. Omitting `--cases` runs the proof, import and axiom checks alone. The replay writes a new directory, checks each archived source, recompiles the complete research closure and compares the full compiler census and object hashes. Run it from this packet directory.

```sh
python3 ../fresh-allocation-controls/cases.py \
  --editor "$PRODUCTION/lean/.lake/build/bin/patchelf" \
  --arm "$ARMHF_LIBZ" --s390x "$S390X_LIBZ" --out "$NEW_CASES"
python3 replay.py --production "$PRODUCTION" --sdk "$LEAN_SDK" \
  --cases "$NEW_CASES/cases.tsv" --out "$NEW_REPLAY"
```

The ten-case driver was run on the coherent closure and matched every expected output line. Five sources qualified and five were refused. Each admitted command output matched the actual pure setter and reopened with both string roles, both version readers and the relocation check. The source experiment and ordinary editor outcomes are recorded separately. [Reopened observations](expected.tsv) · [Control driver](EvalFresh.lean)
