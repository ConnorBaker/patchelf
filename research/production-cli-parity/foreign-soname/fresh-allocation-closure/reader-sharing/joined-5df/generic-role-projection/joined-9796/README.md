# Ordinary SONAME, stored RUNPATH and raw NEEDED on 9796eb3d

The proof roots here target production revision `9796eb3df7ea874e93b056363d0a923040bc7790`. The previous shared-role result targets `5dfb78bf`. The 9796 foreign dispatch handles NODEFLIB alongside other operations. For the plain SONAME command, the proof follows argument resolution, logging, input-file reading, the actual SONAME setter and its publication action in the new executable. It states equality of the resulting IO actions, including any IO failure. It assumes the resolved source bytes at the file-read boundary. [Actual dispatch proof](changed/SonamePublication.lean) · [shared argument and publication actions](changed/ForeignIngress.lean) · [5df baseline](../README.md)

## Source contracts

- **Stored SONAME.** The source qualifier elects both DYNAMIC tables and their string pools, licenses prospective writes, and checks relevant GNU version and cache reads. On success the actual setter edits the last SONAME in each role. The theorem reopens the emitted file, obtains the requested string declarations, and equates each GNU VERDEF observation to its own source observation. Section and runtime observations can differ on the source. [Stored command theorem](../changed/StoredSonameCommand.lean)
- **Fresh SONAME.** The source qualifier checks the allocation family, including the shared source roles, the replacement pool, preserved reads and publication. From those conditions the existing allocator and the normal CLI produce the witnessed bytes. The proof derives the two requested string-role reads on the emitted image, the runtime relocation check, and the two GNU definition reads. The identity theorem separately permits any page and keep setting when both elected last names already match. A missing SONAME and a present empty SONAME have different meanings. [Allocation and identity contracts](../../README.md)
- **Stored RUNPATH.** A qualifying original source carries enough information to compute the setter, reopen the file for removal, and remove again. On the richer source profile the ordered path and nonpath declarations, retained dynamic symbol names, and the runtime relocation record check all refer to the same first output. The relocation check here relates the source and that first output. [Original-source proof and controls](original-path/README.md)
- **Raw NEEDED.** The selected role qualifier still handles the addition and removal counts used by the ordinary commands. The real command adapter uses the current cache and foreign-dispatch guards. Raw argument and response-file resolution have observable IO and are premises at the command boundary. [Normal source qualifier](changed/CommandSource.lean) · [ordinary dispatch](changed/NormalFlags.lean)

The publication guard now uses the actual `ClassView.linuxMips32` selector. Source family restrictions on MIPS publication still apply. The actual public statements cover the plain argv shapes they construct. NODEFLIB composition, arbitrary flags and loader equivalence require their own observations. The five changed common-closure source files add twelve physical lines relative to the same files in the six-root 5df baseline. This accounts for compatibility with the new publication and raw-NEEDED actions. It excludes the separate stronger RUNPATH closure. [Source-by-source hashes and line counts](changed-sources.json)

## What the rebind cost

| Imported roots on 9796 | Research files and physical lines | All files and physical lines |
| --- | ---: | ---: |
| Six common public roots | 66 / 4,593 | 158 / 32,829 |
| Six plus ordinary raw NEEDED main | 73 / 5,068 | 165 / 33,304 |
| Previous row plus original-source RUNPATH, removal and relocation records | 90 / 5,796 | 182 / 34,032 |

Every row includes 90 production files (26,458 lines) and two external Cli files (1,778 lines) in its last column. The six-root research count grew by nine lines from 5df. Including ordinary raw NEEDED main brings that increase to twelve. Adding the original-source RUNPATH theorem to the 9796 union costs another 17 research files and 728 physical lines. Its conclusion includes removal from freshly reopened bytes. The ten historical all-input comparison leaves are additional audit sources, outside these three unions. [Compiler imports](bindings.json.gz) · [combined RUNPATH union](path-union.json)

The strict common-closure check rebuilt 68 of its 73 research modules. The other five matched their earlier source and compiler ancestry. All 2,126 owned declarations passed the standard three-axiom check. The finite controls repeat the 20 ordinary SONAME cases, four identity qualifications, two stored RUNPATH checks, 16 NEEDED core qualifications, 16 NEEDED command qualifications and 24 raw NEEDED executions. For instance, the stored rerooted DSO preserves 28 linked version names and 27 runtime names. A separate observed-identity test distinguishes a matching empty SONAME from an absent SONAME. The all-input comparison theorems concern two qualifier formulations evaluated on this same 9796 implementation. The cross-revision execution comparison is finite. [Provenance](reverse.json) · [raw NEEDED controls](needed-native.json.gz) · [replay](replay.py)

### Reproduction

Use a built checkout at the pinned 9796 revision, the Lean 4.29.1 SDK, and the `proof` directory produced by the [5df replay](../replay.py). The replay reads the existing product and compiles the research clients in a new directory. Its optional parameters accept the original fixture tables and runner sources. The comparison step rebuilds its ten additional files separately.

```sh
python3 replay.py --sdk "$LEAN_SDK" --production "$PROD9796" --parent "$PRIOR/proof" --out "$RESULT"
python3 comparison.py --sdk "$LEAN_SDK" --production "$PROD9796" --stage "$RESULT/proof" --out "$COMPARISON"
```

The extended RUNPATH controls separate the pure theorem from ordinary command admission. Across ten fixtures, nine satisfy the setter's source qualifier, eight satisfy the relocation qualifier and four succeed through the ordinary command. On an apt fixture that succeeds, an alternative provider in a directory named by the stored RUNPATH changes the native version report from 2.8.4 to 9.7.6. Standalone removal and reissue both restore 2.8.4. A second provider with the original spelling of the version number gives identical printed versions even when the loader selects a different file. The loader trace distinguishes those two outcomes. [Source and command outcomes](original-path/README.md) · [provider worlds](original-path/evidence/choices.json)
