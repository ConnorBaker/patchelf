# Reusing actual emitted path acquisition

This f646ffeb ablation removes one repeated `pathNameSource out` from every successful counted-input `MappedPathSet.checkRaw`. Compiled equations preserve the complete results on **all bytes**, including failures and original diagnostics. It is **not a source-size reduction** and is not selected production.

The checker returns `{target // pathNameSource out = .ok (some target)}` after the same semantic/policy/relocation checks. Ordinary `check` projects the original output; `checkRaw` consumes that actual target for its counted-byte check. The proof is erased and target value shared. The old `missing counted target` branch is unreachable after successful `check`; eliminating it preserves errors too. There is no future-check source-admission premise.

`ObservedEquivalence.lean` copies the exact old bodies and proves equality of `check`, `checkRaw`, `finish`, both fallback choosers, and actual `PathOccurrences.check/choose` for arbitrary bytes/modes/source structures/ordinary candidate results. This is component equivalence, not a source-usefulness or whole-IO theorem.

| Compiler-reachable production source | Original | Trial | Delta |
|---|---:|---:|---:|
| Modules |102|102|0|
| Physical |28,386|28,392|+6|
| Nonblank |25,436|25,441|+5|

Full changed module 470→476. Separate old-body/comparison proof 144 physical/122 nonblank; audit 7 lines. Six public equations use only `propext` and `Quot.sound`. Build/replay scripts are further support. The recursive actual compiler `--deps` ledger is in `evidence/actual-cost.json.gz`; these are not lexical import counts. No proof retirement is claimed.

Fresh strict/default 200k builds passed for the full changed module, unchanged PathOccurrences/Flags/Main, comparison and axiom audit. The source-consistent production parent is inherited, **not independently cold-built**. 28 ordinary commands (24 four-source counted cases plus empty/plain requests in both modes) match original f646 native output hashes, process status and complete stdout/stderr. Candidate uses the SDK interpreter with existing production POSIX FFI and actual normal main, not a pure-writer harness. All 28 finite commands succeed and inputs remain unchanged. Error preservation is established by the universal equations; these finite controls do not add refusal coverage. No new product or ELF fixtures were built.

The identical `out` inside checkRaw permits universal reuse. Publication does not have that property: actual `publishPathOrNeeded → publishPathFile → publishFlagFile` can apply cachePublication, lowerExecHeaders and retainStartupTable. flagRunActions also checks original source after cache edit/intermediate choice. Reusing an earlier acquisition requires byte identity or a separate transport proof. Moving choice guards to publication can change fallback admission. This trial therefore leaves final publication checks intact. Broader carrier threading was not pursued after measuring source/proof growth.

## Reproduce

Supply immutable f646ffeb production Lean source+completed imports, Lean 4.29.1, and Cli imports. All 102 parent source/artifact hash and root version include is checked. Only the actual CLI cone is copied; all four affected facets are removed before recompilation. Use a fresh destination:

```sh
python3 build.py --production "$PRODUCTION_LEAN" --lean "$LEAN" \
  --cli-imports "$CLI_IMPORTS" --out "$FRESH_BUILD"
```

The patch changes the actual production module. Receipts preserve earlier namespace-shadowing, missing-version-include and simplification-timeout failures; only final strict builds support conclusions. Parent artifact ancestry is inherited separately from the fresh leaves.

`replay.py --original BIN --candidate WRAPPER --sources FOUR_INPUTS --out FRESH` runs normal commands. `candidate.sh` imports the freshly compiled Patchelf.Main through the interpreter. Set OBSERVED_BUILD, CLI_IMPORTS, LEAN and POSIX_DYNLIB to the fresh build and existing production FFI. The inherited FFI wraps the two generated boxed externs for readArgumentFile/accessBytes and the existing libpatchelf_posix; its exact hashes are recorded in evidence/scope.json, not claimed as a new native build. Exact inputs are available from the [counted-path packet](../../production-cli-parity/runtime-path-stop/counted-path-request/README.md). No receipt's historical temporary path is a required replay dependency.
