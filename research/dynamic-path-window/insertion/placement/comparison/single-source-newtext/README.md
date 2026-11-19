# Compute RUNPATH and its interpretation together

For a pathless ELF64 file with a spare DYNAMIC terminator and room at the end of its existing string pool, the command writes a terminated string and a RUNPATH row into those existing spans. Its result contains the output bytes, the source payload and the pool index, with proofs of how the actual runtime reader interprets both files. The pure operation computes the bytes that establish the effect. The shell command writes the resulting buffer to the caller's output path. [Executable constructor and useful-source theorem](sources/SingleSourceNewText.lean) · [CLI](sources/SingleSourceMain.lean)

## Build and run

Use the Lean 4.36.0-rc2 SDK (b35cb10c) and mathlib checkout 25af27fb with its dependencies built. From this directory, run

```sh
python3 build.py --lake "$LEAN_SDK_LAKE" --mathlib "$MATHLIB_ROOT"
./set-runpath ../runtime-newtext/fixtures/apt.elf out.elf '$ORIGIN/lib'
```

Export both variables before running the shell command. For the shipped apt fixture the command reports index 1691 and 31 original rows. The expected output SHA-256 is `a08d891d9f421b443a55a17d67090169c56a760787b10c40d98a919b69e50886`. It writes binary contents. File mode, filesystem transactions and production CLI dispatch are outside the pure theorem. Both file arguments resolve against the invocation directory. An initial wrapper lost relative file paths when changing to the mathlib directory. The corrected wrapper passed with a space in the invocation directory and both filenames. [Wrapper](set-runpath)

To build the comparison, strong command, diagnostic and review theorems, run

```sh
python3 build.py --group all --out build-all --lake "$LEAN_SDK_LAKE" --mathlib "$MATHLIB_ROOT"
python3 replay.py --lake "$LEAN_SDK_LAKE" --mathlib "$MATHLIB_ROOT" \
  --imports build-all/imports --out replay-output --retained
```

Use a fresh output directory. Add `--true /usr/bin/true` on a host with the exact recorded fixture hash to run the tenth low case. The other nine low cases derive from the shipped apt fixture. The retained cases exercise the ordinary file and a legitimate nonzero symbol-name index pointing at an empty string. Moving that reference onto the proposed write changes the strong command's answer. The raw runtime command still accepts that file. The earlier independent run whose sources changed during execution was discarded. Its successor used a frozen source and artifact snapshot. [Case definitions](cases.json) · [Results](evidence/controls.json) · [Independent retained cases](evidence/retained-independent.json)

The builder draws unchanged modules from sibling checked-in sources and source archives, verifies hashes and uses the baseline's checked compiler. The optional retained/comparison groups also need the six strong sources from the sibling package or its commit d665d60d6caa7d31c64d957789119bfbf812a822 available to Git. Fresh outputs may be built incrementally with `--parent-result` and `--parent-olean` from a previously consistent closure. The package check used the independent baseline closure, compiling 2 command modules over 42 unchanged ancestors, and 13 all-group modules over 77 unchanged ancestors. [Source map and roots](manifest.json) · [Source and owned-declaration audit](evidence/owned.json)

## What is proved

* The requested observation is a present RUNPATH with the requested text, including empty text. The order of retained entries survives. Here `pathMeaning` prepends on the pathless source and the constructor appends. With the tables kept in place, `PathOrderProjection.observe` gives equal observations of those two entry lists. Its nonpath observations still include numeric addresses that can change when another writer relocates SYMTAB or GNU_HASH. The separate `ReferencePath.Effect` compares the elected referents across writers. Selecting a zero-filled pool tail and a successor terminator is a realization policy. [Projected equation](sources/SingleSourceProjection.lean) · [Order projection](../path-order-projection/PathOrderMeaning.lean) · [Cross-writer referent observation](../installed-cross-writer/ReferencePath.lean)
* `accepts_iff` characterizes acceptance by actual source readings and 16 finite resource fields. `run_realize` and `useful` derive successful execution and actual target runtime decoding. Capacity, vacancy and conservative noninterference are sufficient for this layout. The exact source and emitted payloads include the same pool and the original entries followed by the new path entry. The separate frame theorem covers file length and every byte outside the two writes. [Resources and construction](sources/SingleSourceNewText.lean) · [Frame](sources/SingleSourceFrame.lean)
* The outer driver attaches the header, program table, DYNAMIC payload and successor-row results. An erased success proof supplies the decision for the already-read successor. A single decision over `Resources` authorizes the total constructor. The inherited readers still perform their own internal selections. The strong variant still runs its separate source Boundary gate. Neither driver re-runs the old low writer after checking resources. [Executable driver](sources/SingleSourceNewText.lean) · [Strong gate](sources/SingleSourceRetained.lean)
* For **every** source buffer and request, the old low `set` and new low `set` have equal `Except.toOption` results, and likewise after the stronger retained gate. This proves identical successful buffers and equal refusal domains, including malformed or inadequate sources. The proof reconstructs the new resources from old computational success in the reverse direction. Rejections can report different text or a different first error. The resources CLI prints a shorter rejection diagnostic. [Low equivalence](sources/RawAcceptance.lean) · [Strong equivalence](sources/FullCompatibility.lean)
* The stronger source gate protects the named symbol, version and structural ranges elected by its existing reader. Its useful theorem joins this actual gate and the low runtime theorem. Selected symbol-cell equality is proved for the intermediate text write. The general final frame applies to individual untouched bytes. Complete final Boundary interpretation and loader equivalence are outside these theorems. [Strong useful theorem](sources/SingleSourceRetainedUseful.lean) · [Selected-cell theorem and ranges](sources/SingleSourceRetained.lean)

## Which callers change

| Previous caller or proof | Single-source replacement |
| --- | --- |
| CertifiedNewTextMain and RuntimeNewTextCertificate | SingleSourceMain consumes the dependent result directly |
| NewTextMain and RuntimeNewText.set | SingleSourceRawMain and SingleSourceNewText.set expose its target |
| NewTextResourcesMain | SingleSourceResourcesMain uses the same admitted result |
| Runtime path projection over the old set | SingleSourceProjection.projected |
| SourceRetainedNewText, SourceRetainedUseful and RetainedNewTextMain | SingleSourceRetained, SingleSourceRetainedUseful and SingleSourceRetainedMain |
| Clients requiring the old success/refusal domain and exact accepted bytes | RawAcceptance and FullCompatibility prove cross-version correspondence |

The comparison takes the old source from the [frozen low package](../runtime-newtext/README.md) and the [retained gate](../source-retained-newtext/README.md). The union includes the raw CLI recovered by searching callers outside the default certificate import cone, both strong roots, the projection and the apt symbol/GNU observation client. Whole source-cone counts include proofs erased at execution. They count checked Lean files. The wrapper, package builder, evidence and replay infrastructure are additional files. [Per-root source sets and counts](evidence/cost.json) · [Packaging and replay script counts](evidence/support-cost.json)

| Selected Lean source cone | Old physical lines | New physical lines | Change |
| --- | ---: | ---: | ---: |
| Certified command | 5,931 | 5,898 | −33 |
| Raw command | 5,539 | 5,895 | +356 |
| Resource diagnostic | 5,905 | 5,901 | −4 |
| Projected effect | 6,607 | 6,611 | +4 |
| Strong command | 8,902 | 9,258 | +356 |
| Strong useful theorem | 9,266 | 9,269 | +3 |
| Union of migrated public callers | 9,667 | 9,625 | −42 |
| Same union plus new general frame | 9,667 | 9,642 | −25 |
| All reviewed applications, including unchanged callers | 19,015 | 18,973 | −42 |
| All reviewed applications, migration validation and frame | 19,015 | 19,362 | +347 |
| Keep every old API and all 13 new files | 9,667 | 10,167 | +500 |

The bounded case favors the dependent result when migrating the certified caller and its public research clients. A deployment that keeps both generations pays for the compatibility proofs and old APIs. The raw-only and strong command source cones grow because they now import the certification proof. This comparison makes no production retirement claim.

On the recorded apt input the original and replacement certified CLI declarations executed 16 warmed Lean-interpreter calls each, in four alternating ABBA batches. Median elapsed time within the actual commands, including file read, output and summary printing, was 113.05 ms and 49.32 ms respectively. Both wrote the same bytes. These measurements use one file on a shared host and do not estimate native or upstream patchelf performance. [Timings, samples and hashes](evidence/timing.json)

To repeat the paired measurement, pass the baseline certificate's built imports, this command's built imports and a fresh result directory to `python3 benchmark.py --lake "$LEAN_SDK_LAKE" --mathlib "$MATHLIB_ROOT" --old-imports ../runtime-newtext/build/imports --imports build/imports --out timing-output`. Discard the first call of each batch when comparing the samples.

The packaged benchmark was run again against the fresh command imports. Its 16 warmed calls per command produced medians of 58.76 ms for the old command and 46.12 ms for the replacement. Both the direction and the substantially different gap belong in interpreting the first measurement. [Portable benchmark replay](evidence/timing-replay.json)
