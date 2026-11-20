# Canonical VERNEED comparator verification

Use the existing Lean 4.29.1 build of production checkout `c49d2ae8d80fc98997c3c8bd7f715349225cf8c5` and an unused working directory.

```sh
python3 verify.py --lean "$SDK/bin/lean" --project "$CHECKOUT/lean" --work "$NEW_WORK"
```

The builder compiles the registered research sources into a separate import directory, checks their kernels, audits the named laws, and obtains direct dependencies from the compiler. It compares the measured sources, compiled artifacts, direct SDK dependencies and recursive build input digests to the frozen catalogue. Each imported production module comes from the specified checkout and its native build; the parent receipt identifies that build. The counts include entire source files, with shared modules counted once per root. The standalone `Adapter` root provides the production comparison. The research sources apply to the emitted version-need section; see the theorem hypotheses for the available bounds and section-selection conditions.

The two additional proof files follow the section's numeric string-table link on each input. The named replacement theorem interprets the provider spelling and the ordered auxiliary fields in the selected string table. Its source assumptions govern the provider references read by the original replacement decision. The executable `NeedApply` wrapper has the same dependencies as the raw-index comparator.

In `named_replacement`, the right-hand side interprets the supplied original `v.entries` and returns an `Option`. A claim about successful names read from both original and emitted files additionally requires identifying those entries with the original elected section's decode and establishing successful original string lookups.

The final `NeedSource` root obtains the original entries from `e.verneedRaw` using the production decoder and a fuel bound of the selected byte length divided by 16. Under its original-source conditions, including a successful original name read and a stored replacement spelling, `edit_existing_names` proves the edit succeeds and that reopening the result returns the renamed original meanings. The cost of this source-rooted wrapper and proof is reported separately in `records/cost.json`. Its result is an `ElfFile` in memory.
