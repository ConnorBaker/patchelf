# Source-qualified append row through the actual positive splice

This is the next small i386 insertion increment, not a proof that the complete grouped public SET succeeds. It changes no production code and builds no native executable. The existing `insertPath` still supplies the actual tested constructor. The new result proves a source-qualified partial right inverse for its reached two-scalar row-write stage and `installMoves` stage.

`AppendWrite.appended_install` proves, for arbitrary original scalar tape, elected table/active rows, nonzero fitting tag/index and planned placement, that the exact sequence

```
do
  let staged ← writeRow f src (table.pos + rows.size*8) tag index
  pure (installMoves staged cut advance #[move])
```

succeeds and the **actual fresh `Format.rows`** at the transported table origin returns `rows.push (tag,index)`. `writeRow` is precisely the existing `.tag` then `.value` `Format.put` pair in `insertDynamicString`; it introduces no alternate encoding. The complete production caller performs `transportOwners` between that pair and `installMoves`: therefore its join uses the separate `appendRow_source` and `install_rows` laws with the intervening owner-write frame. `appended_install` certifies the combined suboperation only; it does not erase that caller obligation. The conclusion is obtained from the generic existing decoder, not by evaluating or assuming a future reader/check result.

Source/resource conditions are explicit in `Source.Resource`: original nonzero row scalar cells, the next original NULL tag, original table bounds/whole rows/spare capacity, fitting scalar values, source cut bounds and planned payload bounds. The table is wholly on one side of the cut and its transported interval is separate from the copied pool. These last two are sufficient realization restrictions, not ELF meaning or necessary validity. Advancement is arbitrary, including 0, 4096 and 65536. The row theorem covers ELF32 in either byte order; the underlying scalar read transport is class-independent.

`qualify` computes only those original/source-plan facts and returns the theorem's success/readback token. It does not call the constructor or reader on a modeled future image. It is a **row-stage** qualifier: its `src` is the tape entering the reached row-pair stage, not silently the command's entire original file after all earlier writes. Earlier STRTAB/STRSZ, header and owner writes must be transported from the whole original; the integrated owner is deriving that prefix with the same scalar/frame law.

The existing writer also calls original `checkSpare`; the finite driver tests this separately. Physical row realization does not decide semantic branch selection: `Resource` can hold on empty/pathful inputs while the pathless insertion branch does not apply. No claim is made that `Resource` alone implies `insertPath`/`setClassPath`/normal grouped command success.

## Actual consumers and shared action

The proposed shared physical primitive is this two-field `writeRow`, used at an independently elected existing row for update or the original terminator for append. Row selection/position belongs to realization. **Semantic SET remains the existing `checkPathRoleRequest`**: requested path tag/visible counted text plus each role's ordered nonpath references, omitting their interleaving with the path. No optional raw index is added to the requested meaning. The existing `Format.placeRow none` is a *prepend* operation with MIPS debugger-relative adjustment, so it cannot be substituted for append. No MIPS path behavior changes here.

The next semantic composition is: original copied-pool first-NUL support and retargeted STRTAB/STRSZ cells imply `refStrings` on the appended decoded rows, then each elected linked/runtime role discharges `checkPathRoleRequest`. The old `insertion_references` uses a String/NoNull profile and an obsolete traversal; the newer MIPS `path_refs_to` proves updates of existing rows. Neither is falsely instantiated as an absent→present counted append theorem here. The remaining full-file obligations are the actual earlier scalar tape, fresh header/PHT/section/page election and original retained observations. The allocator, runtime and head-integration owners share these exact leaves rather than a duplicate allocator/parser.

## Real source and delimiters

Fixture `2b4b49d3:tests/no-rpath-prebuild/no-rpath-i386`, SHA `abdb6ce248db3287480d717f258fa270b4d3c4bf46754e0b2fa9a69c4f760f70`, is 7328 bytes, DYNAMIC `(1348,240)`, active stop24/spare25, old pool `(548,74)`, cut1336 and actual allocator shift4096. Thus DYNAMIC moves to5444. The requested `$ORIGIN/libs` has12 bytes and appended pool87 bytes. The 4096 aligned shift is this allocator's choice, not requested meaning or a necessity theorem.

`Cases.lean` runs the original-only qualifier and the unchanged actual `insertPath`; on successes it reopens both linked and elected runtime string roles and invokes the actual `checkPathRoleRequest` (three roles). It covers:

- ordinary counted bytes and `X NUL Y`: source resource true; branch true; actual constructor success; 25 rows; correct visible path; all three role requests accept;
- pathless empty bytes: physical resource true, insertion branch false, actual identity and all three role requests accept;
- one/two preexisting path rows: physical resource true, insertion branch false, actual `insertPath` refuses; these are delimiters, not a claim that normal path update should refuse;
- changed spare tag: physical resource false, branch false, actual constructor refuses.

These are finite VM evaluations and kernel-backed row-resource nonvacuity. They are not native-loader evidence or a complete original→public proof.

## Verification and cost

`Source` kernel passes with only propext/Classical.choice/Quot.sound. The full source/artifact/facet/direct-import ledger has13 modules,3052 physical/2739 nonblank lines and14 direct project edges. Six proof leaves account for587 physical/554 nonblank, including187 selected existing scalar lines and49 existing decoder lines. Controls add58 physical lines. Zero production lines changed; Main was not rebuilt. This is coverage, not a claimed whole-public concision win. The full current public Main + these added proof roots is a separate union until its actual caller is integrated.

All seven reused production source/artifact/facet/direct bindings match immutable391's `89f768655` ledger, and each of those source files byte-matches `d9e9a3d88`. `ScalarRead` reuses the selected scalar portion of `path-insertion/ordered/Ordered.lean` (obsolete putFields APIs excluded). `RowDecoder` is the existing generic `MipsRowScan` with its import narrowed to ClassPlacement. InstallReader reuses the published PoolRead copy-frame and Splice byte proofs. Every inherited line is charged. A separate core-Array comparison can reduce inherited byte-frame proof bodies; it is not silently substituted into this frozen baseline.

```
python3 replay.py --lib /path/to/coherent391/build/lean \
  --sdk /path/to/lean-4.29.1-linux_aarch64/bin \
  --repo /path/to/patchelf-lean-rebased
```

The replay verifies all recorded lower source/facet/edge hashes, compiles only six proof leaves in an auto-removed temporary directory, compares all fresh artifacts and compiler-direct edges, kernel-checks Source and reruns six controls. It recovers the tiny source by Git blob; no worktree/native/cold product build is performed. `cost.json` pins the SDK executable and generated counts. `cases.log` is the actual successful driver output.
