The probe reads each original file with `pathNameSource`, follows its runtime VERNEED entries with `demandRows`, and reads all 16-byte parent and auxiliary records from their selected runtime mappings. For each record it resolves the provider or auxiliary index through that role’s own pool and checks the exact fitting rewrite through the first NUL. It also runs `recordsOK` over the proposed physical word containing the original path and terminator. All tests here run on input bytes.

Supply the frozen 9e5495de Lean product directory containing `.lake/build/lib/lean`, its matching SDK, the research import directory containing compiled `SlotEmit` and its dependencies, and the two matching installed Nix binaries. The output directory must be new. The two request files contain the exact fitting operands, without a trailing newline.

```sh
python3 replay.py --sdk "$SDK" --product "$PRODUCT_LEAN" --imports "$RESEARCH_IMPORTS" \
  --cli "$NIX_CLI" --lib "$LIBNIXSTORE" --out "$NEW_RESULTS"
```

The CLI has four providers and 24 auxiliaries per runtime role. The shared library has five providers and 30 auxiliaries. Each file elects two roles at each of five page sizes. The probe also uses three copies of the CLI, changing one original index field in each. It redirects a provider or auxiliary to the final character of the old path, and an auxiliary to the preserved terminating NUL. The two character cases fail name agreement in all ten roles. The nonzero index of the empty string passes. Physical record protection passes on all five inputs.

Each TSV row contains page size, role ordinal, index field offset within the record, record VA, physical record offset, selected pool index, decoded name length, path start, path terminator, pool size, inclusive overlap, coordinate name agreement, whole-role name agreement, physical word offset and whole-role record protection. The input controls do not exercise target re-election or guest loading.
