# Source, compiler bindings, and replay

The source stages use the verified a2ff parent, the committed 878d scan-free refinement, and RemoveFile from the direct comparison at 21835edc. The 151-module union contains 335 direct project imports and 3,632 transitive project pairs. Nineteen research modules required compilation, with 1,392 transitive input-facet sets checked. Every other consumed research module retains its transitive source, imports and compiled facets. Both registered roots passed a second-process Lean kernel replay. The main theorem uses only propext, Classical.choice and Quot.sound. [Actual module graph](whole.json.gz) · [Build-time inputs](fresh-inputs.json.gz) · [Kernel replay](kernel.log) · [Axiom check](axioms.txt)

The 878d native executable digest is bfe91c122a492ef72fbbcab4cf1687ac97d14f28c046ca1a1a9345f0bdefab04. Use the original native bindings.json and the compiled Lean package from that build. With the verified a2ff parent stage, an explicit Lean 4.29.1 SDK and a fresh output directory, run from this directory:

```sh
python3 portable.py --sdk "$SDK" --parent-stage "$A2FF_STAGE" \
  --parent-graph ../../verification/whole.json.gz --product "$LEAN_878D" \
  --native-receipt "$RECEIPT_878D" --sources ../source --out "$FRESH_STAGE"
export LEAN_PATH="$FRESH_STAGE/bound"
python3 ../../verification/replay-source-witness.py "$SDK/bin/lean" cases.tsv classification.tsv
```

Use the prior package's source case manifest with local input paths. A read-only replay with --verify-stage checked all 151 compiled records against the seven packaged source overrides. The ordinary branch here retains the earlier EOF conditions. The widened suffix proof has a separate graph.
