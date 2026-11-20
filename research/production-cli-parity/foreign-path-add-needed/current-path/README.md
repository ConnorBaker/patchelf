# Current RPATH and a new dependency

This source-only sufficient condition covers an existing forced RPATH and a dependency spelling already stored in the original ELF. The new NEEDED row changes the resulting ELF. Both package examples acquire an actual additional loader dependency.

`EqualPath.currentStage` derives the path stage's byte identity from original section, DYNAMIC and string lookup equations. Therefore the existing NEEDED source-only qualifier can operate on the *same original file*. `currentAdd` proves actual ordered stage success, the identity of the intermediate bytes, the exact emitted bytes from finite original assignments, and the fresh linked and runtime dependency/path rows. The remaining agreement premise evaluates each role of the original file against the requested RPATH. All theorem hypotheses refer to the original file and request.

`Reached.reached` connects those hypotheses to the actual ordinary `flagFile` read and its call to `publishPathOrNeeded`. The source theorem proves that the normal command reaches this publication with the computed bytes and requested post-add roles. Publication includes additional cache, relocation and program-header checks. On the two supplied originals the actual native command writes precisely those computed bytes. General success of these additional publication checks and the first allocation of a previously absent path are outside this theorem.

`rebuild.py` freshly compiles six existing research inputs from their Git blob hashes and the two new theorem modules in order against the supplied native product imports. One formerly relevant simp argument is removed from the reused NEEDED proof because the old producer rejected all internal-NUL names before its stored-row search. The theorem statements remain unchanged. The current path and reached-file theorems use only the three standard axioms. Use the Lean 4.29.1 SDK and the completed ffeeac40 product with its Cli dependency.

```sh
python3 rebuild.py --repo "$GIT_CHECKOUT" --product "$PRODUCT_LEAN" --lean "$LEAN" --out "$NEW_PROOF_DIR"
python3 cases.py --editor "$EDITOR_UNDER_TEST" --product "$PRODUCT_LEAN" --lean "$LEAN" \
  --qualifiers "$NEW_PROOF_DIR" --out "$NEW_CASE_DIR" --packages "$PACKAGES" \
  --guest "$GUEST_SYSROOTS" --clientarm "$ARM_LOOKUP_CLIENT" --client390 "$S390X_ZLIB_CLIENT"
```

The input is constructed with the ordinary editor from each original Debian libz, installing a forced RPATH and an initially unreferenced counted-tail spelling. On this input the existing-path gate and NEEDED source qualifier run independently before the predicted output comparison. The requested library was absent from the active rows before the compound command. Native output equals the prediction on all 132,760 ARMhf bytes and all 125,304 s390x bytes. Both real loaders call zlibVersion successfully with the new provider present. Removing the provider causes the ARMhf client to exit 21 and the s390x client to exit 127. Changing the requested path by one character makes the original source qualification fail. See `ffee-cases.json`.
