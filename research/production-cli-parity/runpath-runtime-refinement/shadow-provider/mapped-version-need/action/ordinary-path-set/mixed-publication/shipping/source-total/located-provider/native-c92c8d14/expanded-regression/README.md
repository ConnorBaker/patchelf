> Superseded oracle: the executions below remain historical. Use [corrected final regression](corrected/README.md), source6ed861333, which fixes imported/exact binding semantics and reruns all82local cases on the same native.

# Added semantic regression, same native

Test-only source `ebacb0c555cffb1ea3ea44609d86ecf2257813ad` is based on exact c92. Its four tracked files add one auto-discovered local case plus a self-contained compressed ELF fixture, independent reader and fixture explanation. The test needs no research archive at runtime.

On the already-built SHA256 `c08a20f024939600f0176b6515faeb9d8196accbcf79f8bd39c83c9d47082d5c`, the case separately exits zero. The entire expanded local `run.sh` then passes **81 / 0 / 1** (pass/fail/skip), all 82 cases. Every previous one of the 81 local verdicts agrees exactly; the newly added `68-cli-runpath-needed-version-overlap` passes. Both normal option orders and fresh/existing destinations are checked through independently reopened linked/runtime path, provider, VERSYM and VERNEED observations. The executable was not rebuilt.

The existing parent `suite.json.gz` remains the immutable historical 155-case suite run (65/0/9 official,80/0/1 local), with unchanged scripts/fixtures. The expanded run is separate: same exact c92 binary, old test snapshot plus the four explicitly hashed test-only files. The earlier official results are not represented as newly rerun during this extension.

The test author independently replayed a clean four-file extraction from cwd `/`: selected87a fails with its original refusal, eff95 and c92 pass. `independent-author.json` records this separately attributed comparison. No output-layout or placement coordinates are asserted by the test. Author reader mutation probes for low version index, version flags and provider selection are separate evidence.

After the parent's clean replay, run `python3 expanded-regression/replay.py REPO STAGE` to reproduce this extension without another build. It expects the new test files to be absent initially and checks the exact existing native hash. The recorded source-only script syntax is checked; no second full build replay was performed.
