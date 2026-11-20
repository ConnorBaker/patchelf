# Share two reads in the original forced SET qualifier

The source qualifier for the literal `--force-rpath --set-rpath` command now evaluates a section projection once and consumes the relocation read it already paid for. Its full `Except String` result is equal to f2134dcb for every input, literal request, source path and destination. The actual writer and public theorem statement stay the same. The source domain remains the original cache-bearing fitting profile.

The section table is projected from the original file and the proposed assignments. `withPair` passes the resulting view and its equation to its callback. The updated mode callback still acquires the original roles before testing the view against the elected fitting view. Thus an earlier role error takes precedence in both versions. The further comparisons require the original source license. An old callback can ignore the two extra arguments.

`Relocations.observedPair` returns an erased existential for the source and target relocation reads. Its proof supplies the singleton table needed by the public constructor. Earlier calls on the trailer-stripped body and later calls on the original full file remain separate. The preserved `observed` API projects equality from the witness for the other callers. Lean's generated C for the previous mode callback contains a call to `Projection.table`, and the previous publication body contains a call to `relocationViews`. Their selected successors omit those calls. The outer publication still calls `Projection.table`, and the relocation certifier still reads its source evidence. This comparison concerns the executable source qualifier. The normal native binary is the original f8 build.

## Cost and verification

| Actual public cone | f2134dcb | Generic successor |
| --- | ---: | ---: |
| Literal theorem | 354 modules, 48,853 physical | 354 modules, 48,853 physical |
| Case including runner | 355 modules, 48,863 physical | 355 modules, 48,863 physical |
| Five edited modules | 305 physical | 305 physical |

One nonblank line is removed from each complete cone. Seven physical lines saved by the core `Array.map_congr_left` and `Array.filterMap_map` proof pay for extending the witness and callback. No SDK or Mathlib import was added. The narrower first trial saved ten additional physical lines by specializing the public callback. The generic interface supports other original-role producers. The kernel checks that its concrete qualifier is definitionally equal to the specialized body.

The four separate equivalence proofs cost 93 physical lines. The frozen predecessor declarations used for comparison occupy 192 generated source lines in five files. `compare.py` obtains their actual bodies from the original source materialization and changes the declaration bindings so both can coexist. The original mode callback adds 23 unchanged comparison-only lines. The specialization witness is generated from a patch and checked by reflexivity. The finite relocation control runner costs 17 Lean lines. These files are excluded from the public cone. See [cost.json](cost.json).

`withPair_eq_original` proves exact result equality for every callback that agrees at the observed projection. `qualifyCommand_eq_original` specializes it to the elected mode callback. A successful result carries the exact emitted bytes, public IO equation, validation, NOTE result and actual path check. Earlier failures retain their exact diagnostic and ordering. `ReaderControls.lean` independently exercises equal and unequal duplicate RELASZ rows, a missing size, an unmapped RELA address and a truncated header. Both duplicates report an ambiguous coordinate even when their values agree. The header fails before the relocation reader. These fixtures do not extend the ELF or native-loader scope of the theorem.

## Reproduce

Use the pinned Lean 4.29.1 AArch64 SDK recorded in the original-command manifest. Set `repo` to the checkout containing this packet, `here` to this directory, and `work` to a new directory. Pinned external Lean Cli source is fetched by content-verified source path, or an existing checkout can be supplied with `--cli`.

```sh
mkdir -p "$work"
python3 "$here/rehydrate.py" --repo "$repo" --sdk "$sdk" --work "$work/base"
python3 "$here/compare.py" --sources "$work/base/src" --baseline "$work/base/lib" \
  --sdk "$sdk" --work "$work/compared"
```

The first command materializes all 355 sources from the original routes, with Git blob IDs and content-verified fallback copies of 233 modules for clean checkouts lacking their earlier unmerged Git refs. The snapshot-only audit checks recovery using only blobs present in the checkout tree, including the integrated 37990ae1 tree where f2134dcb is outside its ancestry. It checks the 13 SDK inputs registered in the original manifest and the include_str version file. The complete current fresh closure replays the same source with the selected SDK. Of 691 owned facets, four historical .olean digests differ. [fresh-delta.json](fresh-delta.json) records both digests for each. VersionEnrollment is the first difference, despite equal direct inputs. Its archived digest was not reproduced. Rebuilding it with one or four compiler workers gave the same fresh digest. The other three affected digests are FinalVersions, VersionCheck and PairPublication. The checker verifies each of the 1,757 direct facet bindings against the coherent fresh closure. An existing rehydrated prefix may be audited by adding `--verify-existing /path/to/lib` to the first command in a new work directory.

The second command source-rebuilds all 12 affected public modules, including the runner. It then compiles the old declarations and the new comparisons, and runs Lean's kernel checker on the public theorem, its all-input equality and specialization. To run original-specific controls or to compare the whole output with an independently regenerated normal command, use the new prefix ahead of the baseline.

```sh
export LEAN_PATH="$work/compared:$work/base/lib"
python3 "$here/comparison/challenge.py" "$cached_library" "$sdk/bin/lean"
"$sdk/bin/lean" --run "$work/compared/OriginalResourceCase.lean" \
  "$cached_library" "$literal_request_file" "$expected_native_output"
```

The independent fresh f213 run certified all 8,456,969 bytes for the original Nix CLI. The specialized candidate run certified all 11,122,225 bytes for the original Nix library. Its native reference was independently regenerated before comparison and had SHA-256 c19fc4a5ed487939b88b968794f7cf3121106b0484eddba1aeb53e487c8e5df3. The kernel-checked `specialized_eq` transfers the library result directly to the generic successor. `qualifyCommand_eq_original` transfers the CLI result. The recorded elapsed times are individual observations under concurrent load. [Original control inputs and results](ordinary.json)
