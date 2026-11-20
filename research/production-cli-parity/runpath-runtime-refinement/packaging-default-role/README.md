# The normal packaging command chooses its physical cover

A caller supplies an input, RUNPATH text, insertion destination and removal destination. The four-argument command now requires the same runtime relocation contents across all three files and chooses its own means of preserving them. The existing `--runtime-relocations` spelling is also accepted. Both forms call the same `PackagingAppend.run`. The command first tries stored or vacant string placements. When rehoming the tables, it tries the JMPREL cover and then the adjacent-window cover on the original bytes. Each successful branch proves the same requested observation. A caller that independently elects a particular physical window can still use the original lower operation. [Command](sources/PackagingAppendMain.lean) · [Choice and result](sources/PackagingAppend.lean) · [Earlier explicit-window operation](../ordinary-source-rehome/README.md)

The relocation reader returns the optional MAIN and PLT widths and their actual mapped bytes, elected separately in the source, middle and final files. It distinguishes absence from a present zero-width role. The existing result also carries the ordered string and declared-symbol observations, relocation geometry and referents on the supported AArch64 profile, eager masked version indices, and both runtime and linked GNU version observations. This research command covers pathless inputs admitted by its source predicates. Whole loader behavior and production parity remain open. [Contents and byte-order proof](sources/OptionalRoleBytes.lean) · [Parent scope](../packaging-optional-role/README.md)

Two source families require different realizations of the **same** content request.

| Original file and request | Previous four arguments | Explicit adjacent window | Explicit JMPREL window | New four arguments |
| --- | --- | --- | --- | --- |
| Original NOW and lazy, `$ORIGIN/lib` | Refuses | Refuses | Succeeds | Succeeds |
| No-spare, interior 48-byte PLT, `shared` | Succeeds | Succeeds | Refuses | Succeeds |

On the original NOW and lazy sources, the native provider result stays 22 through insertion and subsequent removal with the fixture provider. Moving the dynamic pointer to the other real table yields 11 throughout. The lower adjacent request still rejects its conflicting raw watch. The no-spare interior table starts 24 bytes into the selected section, where the stricter exact-start cover refuses but the adjacent cover preserves all 48 mapped bytes. Each accepted operation's ELF outputs were reopened. Refusals preserved both existing destination sentinels. [Physical-cover executions](physical-covers.json) · [Normal command controls](controls.json)

The public source predicate now includes either proven rehome cover or a supported pool placement. Its evidence describes the original ELF and request. The separate literal witness constructs the predicate from actual source reads and consumes the normal command's success theorem. Its `prior_source` lemma embeds the exact preceding four-argument source predicate in the new one. The tests do not establish inclusion of every earlier historical implementation's domain. [Public theorem](sources/PackagingAppendUseful.lean) · [Source-only witness](source-witness/NormalSourceWitness.lean)

## What changed the size

| Matched caller | Modules | Physical Lean lines | Nonblank |
| --- | ---: | ---: | ---: |
| Previous optional command | 414 | 35,042 | 32,188 |
| Normal command with common meaning | 414 | 35,030 | 32,177 |
| Normal useful theorem | 413 | 35,011 | 32,159 |

The ordinary source predicate and CLI expressing the same request remove eight physical lines. Four more disappear when the proof relating mapped bytes and typed rows composes two `Option.map` operations with Lean's `Option.map_map` and `Function.comp_def`. The law already proved for each range supplies the actual bytes. The coordinate-sensitive diagnostic and all public reader statements remain available. The result still costs 343 physical lines more than the earlier 34,687-line compact command, which had a narrower source and observation profile. It costs 16 more than the older 35,014-line command. Neither is an equal-contract concision win. [Verified scopes](verification.json) · [Previous per-module costs](../packaging-optional-role/line-deltas.json)

A competing formulation derived `Result.runtimeBytes` once at the outer boundary. It stored three input-read/order witnesses in its result and exposed the original law through a theorem. Three freshly compiled modules and four matched control runs passed. The formulation added one physical line, had the same nonblank count, and made constructing the result require different evidence. We retained the existing record interface. [Alternative source](alternatives/PackagingAppend.lean) · [Trial receipt](alternatives/boundary-trial.json)

The final four changed sources triggered six fresh project modules. Lean’s direct dependency reports agreed with the prior graph. All 1,991 recorded transitive artifact bindings of the six match, and their 159 declarations passed the standard-axiom audit. The remaining 409 modules came from the frozen parent with identical transitive sources and artifacts. The separate witness is outside the 415-module total. [Source pins](sources.json) · [Binding checker](check.py)

## Replay

Use the SDK, mathlib checkout and upstream fixture builders from the [preceding package](../packaging-optional-role/README.md). From this directory:

```bash
python3 check.py
python3 ../packaging-optional-role/build.py --repo "$REPO" --out "$BUILD" \
  --overlay "$PWD" --parent common --parent-imports "$PREVIOUS_BUILD/imports" \
  --lake "$LAKE" --mathlib "$MATHLIB"
python3 ../packaging-optional-role/controls.py --ordinary --lake "$LAKE" --mathlib "$MATHLIB" \
  --imports "$BUILD/imports" --sources "$BUILD/source" --previous-cases "$COMPACT_CASES" \
  --original-sequence-cases "$REHOME_CASES" --out "$NEW_CASES"
python3 source-witness/replay.py --lake "$LAKE" --mathlib "$MATHLIB" \
  --imports "$BUILD/imports" --cases "$NEW_CASES"
python3 compare-covers.py --lake "$LAKE" --mathlib "$MATHLIB" --compact "$PREVIOUS_BUILD" \
  --explicit "$EXPLICIT_BUILD" --cases "$NEW_CASES" --out "$NEW_COVER_CASES"
```

Both command spellings accepted an input literally named the flag and relative output paths containing spaces, preserving both expected byte arrays. [Control](relative-cli.py) · [Observed arguments and outputs](relative-cli.json)

The parent imports argument is optional. Source reconstruction checks all selected digests and can also be run with `--prepare-only`.
