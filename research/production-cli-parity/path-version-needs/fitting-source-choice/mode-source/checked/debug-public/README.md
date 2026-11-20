# Explicit debug and forced RPATH publication

`DebugShell.qualify` computes a write schedule from the original ELF bytes, requested text and literal filenames. For an admitted source it returns the schedule and a proof about the actual `Patchelf.CLI.runFlags` call. The proven command order is

```sh
patchelf --force-rpath --set-rpath TEXT --output DEST --debug FILE
```

When the handler's original file read succeeds with those bytes, its action equals writing that schedule's result to DEST, performing the existing executable-mode handling for a new file, and issuing the existing warning when applicable. The surrounding IO equation retains the environment lookup, debug enablement, processing message, exception handling and exit status. A destination write or chmod can fail. The theorem on parsed arguments additionally permits any number of debug switches at any list split for the specific CLI predicate that selects ordinary SET. General argument reordering, filesystem races, other commands, CLI help/usage and environment-sensitive loader behavior have separate semantics. [Source qualifier and literal dispatcher](source/DebugShell.lean) · [Actual file-handler equation](source/DebugPublic.lean) · [General parsed-flag eligibility](source/DebugEligibility.lean).

The original file qualifies through its existing source-derived version, relocation, object, footprint, validation and trailer resources. The same ordinary writer and publication action serve the older forced command. Removing the explicit debug flag from every command would also affect singleton-sensitive diagnostics for unrelated operations. [Shared writer and publication equations](source/DebugEquations.lean) · [Generalized selection](source/ForcedPublish.lean) · [Old and explicit argument cases](source/FileCommand.lean).

On the original source with canonical version links and on a second source whose version section links a different string table, the certified schedules give the exact native bytes. The narrower qualifier declines both a self-linked version section and a live object's conflicting tag bytes. Those refusals describe this source family. The native controls record a processing message for both positive files, provider results of 35 and 99, and the empty reference-scanner output. [Inputs, exact receipts and diagnostics](fixtures.json).

| Closure | Modules | Physical lines | Nonblank lines |
| --- | ---: | ---: | ---: |
| Previous forced publication | 225 | 41,481 | 37,512 |
| Forced publication rebound on the new product | 226 | 41,536 | 37,559 |
| Explicit debug with literal parsing, logs and file publication | 228 | 41,619 | 37,637 |
| Explicit debug trial command | 229 | 41,632 | 37,650 |

The old publication acquired one product line and 54 research lines through shared proof changes. The explicit-debug theorem adds 83 physical lines beyond that endpoint. Both commands use the same native product. Twenty-one original research modules were built along the production source reverse, 99 previous research modules were reused, and five new modules were checked. The union includes the old raw-mode and diagnostics roots. Its 234 modules have 496 direct project edges and 259 direct SDK edges. Some rebuilt artifacts are byte-identical to their predecessors, so counts of differing hashes and counts of compiler invocations answer different questions. [Complete closure costs](cost.json) · [Source reverse](source-reverse.json) · [Direct compiler bindings](sources.json.gz).

## Replay

Use Lean 4.29.1 and the built project at product `fc6bd7d7971bffb0abd9c5481ff08953eb931cf5`. The original verification used the Linux AArch64 SDK with the registered hashes. All unchanged research sources are recovered from the in-repository source archive pinned at `39ef2bdf1fd0d2d96c0836a3cc3a33f8d2a0c8d6`. The seven added or changed modules are plain files in this directory. The replay enumerates actual compiler imports, verifies the hashes of all bound sources and artifact facets, runs the kernel checks, and evaluates the executable qualifier on four included inputs. The optional native comparison reruns both positive commands, checks the actual output bytes and the complete stdout/stderr streams.

```sh
python3 replay.py --sdk "$LEAN_SDK" --product "$PRODUCT/lean" \
  --exe "$PRODUCT/lean/.lake/build/bin/patchelf" --out "$FRESH_DIR"
```

A prior verified research artifact directory can be supplied as `--imports PATH`. The repeatable `--rebuild NAME` option then rebuilds the selected module and its source dependents. [Replay implementation](replay.py)
