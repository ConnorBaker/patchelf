# Source-qualified public NEEDED replacement

A changed NEEDED request now has a useful-source theorem for the **actual production command** on a bounded file profile. The producer reads the original ELF, elects its runtime and section-linked pools, computes one code for both readers of each physical index word, and applies simultaneous byte-name substitution. The public theorem derives success of the real parse, edit, retained-program step, trailer policy and validator inside the command. It yields the requested ordered dynamic and version-provider names, and retains the selected GNU version requirements, including auxiliary hashes, flags, raw version indices and decoded names. The reached public operation performs the normal explicit output-file write and chmod policy. [Public theorem](NeededCommand.lean) · [Proof-carrying source qualifier](NeededWitness.lean)

Available contains original-file observations and finite resources.

- The actual source parser reads an ELF64 little-endian ET_EXEC or ET_DYN with PT_DYNAMIC. Both source name views, selected GNU versions and the ordinary typed ELF source are readable. Every changed word must have a jointly readable stored code across its actual numeric pools, and each retained reader must admit all proposed overlapping byte assignments.
- The source header and typed tables have sufficient protected bytes. The separately named .dynstr used by the production validator must accept the prospective DYNAMIC string indices. Other retained typed section roles have the source resources required by the validator. [Validator proof](../needed-source-validator/README.md)
- The original parser finds no section named `.note.nixos.ldcache`, no retained program payload intersects the pool, the original body ends at EOF and every unowned hole has zero bytes. These are sufficient profile restrictions. The literal command has one --replace-needed, one nonempty explicit --output destination and input.elf. It uses default section-history policy.
- Ordinary text enters as UTF-8. Process mode uses the actual two operand reads, including raw non-UTF-8 argv. The reached-world condition ties a successful normal filesystem read to the qualified input. Equality to the actual output action retains the ordinary logging, error, write and chmod behavior. Successful filesystem operations, atomic replacement, arbitrary requests and unrestricted provider behavior remain outside the theorem.

On the real 70,496-byte native fixture, runtime and GNU version section selections use distinct string pools. The qualifier for libalpha.so → alpha.so produced exactly the normal CLI output, hash 2f31794016931831b08f68f181dd96132056e3b866f64aeadc7e5d705889ab51. Replacing the first source byte of the name in both pools by FF and passing that byte through the actual POSIX command produced a second byte-exact result. Both outputs ran successfully with the elected compatible providers. Missing paired codes and the separate .dynstr bound of 157 versus a requested index of 174 caused refusal with the preexisting destination intact. The latter file has a source accepted by the ordinary typed validator and a stored write admitted by both semantic string pools. [Original controls](native.json) · [Joined controls](native-joint.json)

Both the raw-operand revision 1fc1742 and the subsequent layout-sharing production 287bdfe compiled all 19 research modules afresh on their respective production builds. All 671 owned declarations had only standard Lean axioms. The endpoint uses 1,441 research lines, including 888 from nine validation and earlier modules. Its full repository-owned import closure is 27,811 physical lines on the original production and 27,487 on the joined production, including meta imports, proofs and shared modules. The 13-line witness runner, Python support, SDK and external packages are separate. The proof retires no production code. [Source cost](source-cost.json) · [Original build](verification.json) · [Joined build](verification-joint.json)

## Replay

Use the repository with the history named in the source pins, the release Lean 4.29.1 SDK on PATH and a native little-endian AArch64 build environment for the executable controls. The verifier uses the source-matched production build created below. Set PACKAGE to this directory and REPO to the repository. [Source pins](source-pins.json)

~~~sh
work=$(mktemp -d)
git -C "$REPO" worktree add --detach "$work/production" 1fc1742
(cd "$work/production/lean" && lake build)
python3 "$PACKAGE/verify.py" --lean "$(command -v lean)" --repository "$REPO" \
  --production "$work/production" --output "$work/proof"
python3 "$PACKAGE/../production-needed-controls/fixtures.py" --out "$work/fixtures" \
  --seed-writer "$work/production/lean/.lake/build/bin/patchelf"
python3 "$PACKAGE/replay.py" --lean "$(command -v lean)" --production "$work/production" \
  --imports "$work/proof/imports" --fixture "$work/fixtures" --output "$work/controls"
~~~

For the joined run use the 287bdfe checkout and pass --revision 287bdfe to verify.py. Local source files and original Git-pinned borrowed modules are recompiled together. Output.lean is the previously ported publication model with the actual raw-operand helper unfolded for this production source. Source and typed qualifications read the original file. The proof shows why the parser and validator succeed on the emitted words. The separate native replay executes the production command and compares its bytes.

Cache removal with index reordering, source re-election after that operation, grouped CLI edits, nonempty retained history and fresh string allocation require additional useful-source arguments. Actual cache-drop fixtures exist separately. Their finite positive executions do not establish this source-qualified theorem for those branches.

The unchanged 19-module proof and four native controls were replayed on production f639798 after its dynamic-map retention refactor. All 671 declarations passed the standard-axiom audit and the native receipt is byte-identical to the previous joined receipt. [Verification on f639798](verification-map-retention.json)

## Runtime cache election

The original source qualifier accepts the hidden-version input. Renaming only the cache section in the section-name table leaves the mapped NixOS record at file offset 131072. The actual `--replace-needed libalpha.so alpha.so` changes a GNU version provider and requests cache invalidation. The historical proof predicts the exact bytes emitted by f639798, including the retained note. Production 62f0da2 finds its physical owner and removes it. The older exact-output theorem therefore needs a different source condition on this revision. For the canonical section spelling both commands remove the note. On the separate native Nix requester the DT_NEEDED-only suffix replacement requests no invalidation and both executables retain the same descriptor. That requester falls outside the old qualifier's trailer profile. Reference C retains the hidden note in both cases. These observations concern the note, and establish no provider-world equivalence. [Three-source results](hidden-notes.json)

To regenerate, first build the historical proof imports on f639798 and generate the versioned cached native input using the adjacent production-needed-cached replay. Run the following with fresh output and the real native requester for the optional third case.

```sh
python3 "$PACKAGE/hidden_note.py" --lean "$LEAN" --production "$OLD" \
  --imports "$WITNESS_IMPORTS" --cached "$CACHED" --out "$NEW_DIRECTORY" \
  --requester "$HIDDEN_REQUESTER" --fixed "$FINAL_62_EXECUTABLE" --upstream "$REFERENCE_C"
```
