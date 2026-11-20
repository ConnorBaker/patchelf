# Ordinary AArch64 RUNPATH publication

On product `3d4db3fdf833948d67990bb34694b3db8aaaab46`, `source_publish_both` brings the ordinary native `--set-rpath` write and the independently bounded runtime and linked string observations onto the same byte array. Its inputs are the original stored-path qualification, source-side relocation and native validation resources, original format/parser/cache facts, and a successful filesystem read of those original bytes. It specializes the command to page size 4096 and the ordinary conversion to RUNPATH. [Theorem](NativeBoth.lean)

The conclusion identifies the bytes passed to the actual output action, validates them with `validateBytes`, and retains the elected numeric relocations. Each origin decodes the same requested ordered references and the same full optional dynamic-symbol name array. The result holds for the array size elected from the input. A separate pure removal *on those same bytes* restores the original registered observations and a second removal returns identical bytes. The IO equation includes the log, output creation/write, conditional chmod, and warning. Filesystem errors remain possible. The removal result is a pure reader/writer equation.

The unchanged 34-line `OriginalNativeSet` source supplies `source_write`. Its 9796 prerequisite used that product's stored-path qualification. On B the declared DYNAMIC counts bound the shared row scan, and the section string size and runtime DT_STRSZ bound the bytes used to elect the requested spelling and to read names. The native qualification still checks the source model for every native DYNAMIC section. `original_both` independently supplies the two observations; equality of successful results from the actual setter identifies its middle bytes with the published bytes.

The native reverse uses the 9796 source that publicly exports the existing `SonameProjection.planned_read` theorem. B's `PathScalarRecords` calls it after removal of its local copy. The original 9796 native role used `SonameRelocations.qualifyStored`; this binding retains B's `PathPublication.qualifyRelocations` through its selected `StoredPathRole`. The old/native source and artifact pins distinguish these interpretations. [Comparison](comparison.json)

## Replaying the binding

Supply the built B Lean project including its pinned Cli dependency, a Lean 4.29.1 SDK, and a new output directory. The script verifies source and artifact hashes, extracts the research sources, and compiles all 47 research modules with warnings as errors. It checks the previously compiled native production facets before use. Python 3.12 or newer is sufficient. [Replay](replay.py) · [Source and artifact manifest](sources.json.gz) · [Research sources](proofs.tar.gz)

```sh
python3 replay.py --product /path/to/repo/lean --sdk /path/to/lean-4.29.1 \
  --out /path/to/new-replay --jobs 2
```

To execute the source witness on a fixture, use the recovered imports and pass the original binary and exact requested path text.

```sh
LEAN_PATH=/path/to/new-replay/imports /path/to/lean-4.29.1/bin/lean \
  --run /path/to/new-replay/src/PublicWitness.lean /path/to/input 'libc.so.6'
```

`sources.json.gz` records each module's direct imports, source, facets, and status in the first binding. The initial native binding compiled 30 research modules, reused 17 previously checked research artifacts, and consumed 91 prebuilt product and Cli modules. The replay also recompiles the 17 retained modules. `PublicWitness` compiles as a separate root containing `main`. The standalone `NativeBoth.lean` is identical to its archived copy.

The clean replay compiled all 47 research sources in a new directory containing a space. All 47 resulting `.olean` hashes matched the original binding. The kernel reported only `propext`, `Classical.choice`, and `Quot.sound` for the joint theorem. [Replay receipt](cold-replay.json)

The compiler counted 115 modules and 29,704 physical lines for B's `OriginalNativeSet`, compared with 115 and 29,706 for its 9796 counterpart. Including the two-origin and reopened-removal theorem gives 137 modules and 30,643 lines. The executable source witness gives 138 and 30,707. [Compiler costs](cost/README.md)

Two additional AArch64 package inputs independently shorten either DT_STRSZ or the numeric linked string-section size to 1660. On each, the cold-replayed public witness selects `GLIBCXX_3.4.32` at stored index 1540. Both original inputs also have ordinary-command and glibc runs in the provider controls. The B output selects the marked provider reporting 9.7.6; the 9796 output selects the system provider reporting 2.8.4. The recorded hashes identify the two input files for replay. [Source witness and guest results](provider-source-witnesses.json)
