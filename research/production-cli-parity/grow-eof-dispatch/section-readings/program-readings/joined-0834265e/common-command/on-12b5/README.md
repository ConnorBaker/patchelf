# Shared external command proofs on 12b5c9f2

The shared MIPS and i386 caller uses the same theorem sources as on 0834265e. It now imports the four changed shipping modules for the shared ordered optional-name action. The independently compiled i386/library tier contains 210 modules. We verified its source and facets by value, used its updated OrderedMeaning proof, and rebuilt the 57 further research modules whose inputs depend on its changed bindings. The other twelve nodes outside that tier retain their verified sources, artifacts and direct compiler inputs. [Source revisions and parent ledgers](inputs.json) · [Recompiled modules](affected.json)

| Closure | Modules | Physical lines | Nonblank | Direct imports |
|---|---:|---:|---:|---:|
| MIPS | 227 | 38,072 | 34,321 | 485 |
| i386 | 198 | 36,576 | 32,929 | 430 |
| twoEndpoints | 266 | 40,265 | 36,372 | 563 |
| singleClient | 267 | 40,283 | 36,387 | 565 |
| fullLibraryAndEndpoints | 278 | 45,520 | 41,206 | 643 |
| fullLibraryAndClient | 279 | 45,538 | 41,221 | 645 |

The final graph was checked using the compiler’s actual direct imports and seven kernel replays. The 18-line PackageCommands client again consumes both source-to-command theorems with one filename witness. No shipping files or external MIPS theorem sources were edited in the transfer. [Bindings](bindings.json.gz) · [Costs](cost.json) · [Common client](../source/PackageCommands.lean)

Eight ordinary i386 Main calls have the same status, diagnostics and output digest as 0834265e. Four qualified commands produce the certified bytes. Two existing-path commands succeed outside the qualifier. Two longer requests refuse and retain both the initial destination bytes and its mtime. Reopening the six successful outputs recovered the same counts of startup requirements and relocation-selected imports as on the predecessor. [i386 results](ordinary.json) · [Reopened observations](predictions.log)

The four MIPS sources exercise a genuine executable, split path ownership and two registered header aliases. The 32 literal Main results match the earlier output and diagnostic logs. The 24 admitted commands emitted exactly the source-qualified bytes. All eight byte-7 conflicts refused and left the initialized destination untouched. All 32 also checked the complete original bytes after the operation. These comparisons use the Lean evaluator running the actual Main. [MIPS original fixture digests](mips-inputs.json) · [MIPS command outcomes](mips.log) · [Compiler and kernel result](replay.log)

With the two source-matched proof tiers, the replay copies the required files by value, rebuilds only the affected research modules, compares the resulting graph against this ledger, and runs the forty original command controls. It removes its temporary prefix on exit.

    python3 replay.py --repo /path/to/patchelf --common /path/to/verified-0834-common --peer /path/to/verified-12b5-public --sdk-bin /path/to/lean-4.29.1/bin
