# Source-qualified package path growth on 35d and the 1c4 source closure

The same Lean constructor now produces the whole modified file together with a proof about the actual forced class setter on 35d369e2. Its second proof establishes the selected path, counted storage, retained ordered references, roles, version and object meanings, and relocation reads on that file. The ELF meaning, original-only qualification and all 112 supplemental proof and test sources have the same text as the 9c1 packet. The selected writer and readers are resolved afresh in one 35d compiler environment. [Public result and admission equation](../PublicFile.lean) · [Qualification and design limits](../README.md)

The changed code generalizes the physical read set used to protect MIPS string edits. The old path-edit call still passes the empty list of extent fields. A separate all-input default-reader and setter law compares the two implementations. Here the use of the updated reader inside the source qualifier and inside the reached setter is checked by compiling the entire result against those declarations. This gives a direct proof of the final file on 35d. The 1c4cea1f9 source change affects ByteRoundtrip, which is outside the graph. The replay checks each of the 53 reached product sources against both immutable Git revisions. The independent native compiler comparison addresses other parts of the product. [MIPS reader change and cold build](../../../../../../../../mips-runtime-debug/active-debug-add/adjacent/README.md)

The public theorem reaches 161 project modules, 26,662 physical lines and 299 direct project imports. Across all 165 proof and control modules, the two source changes are ClassDynamicRows and ClassPathSlot. Every direct import name is unchanged. The increase of 74 physical lines relative to the 9c1 endpoint comes entirely from the reached product sources. The four enrolled original package files include two providers with genuine REL records. The direct source qualifier runs on their nonidentity path scrub. The replay compares the same ten final files, exercises the two earlier identity requests, and constructs two distinct files accepted by the ELF meaning. [Source and compiler ledger](bindings.json.gz) · [Reachable source counts](cost.json) · [Source and output hashes](outputs.json)

On a machine with Lean 4.29.1 and the pinned Lean CLI source repository, the following recreates the selected product without a historical build directory. Both programs verify source inputs and the proof runner checks the resulting product facets against the recorded cold build. The product can be removed as soon as the proof run ends.

```sh
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
python3 "$REPO/research/production-cli-parity/mips-runtime-debug/active-debug-add/adjacent/lower.py" \
  "$REPO" "$LEAN_CLI_REPO" "$SDK" "$work/product"
python3 ../replay.py --adjacent --sdk "$SDK" --selected "$work/product"
```
