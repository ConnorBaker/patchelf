# Verification of removal with an EOF suffix

Lean 4.29.1 replayed all four registered roots. The union contains 155 project modules with 342 direct imports and 4,039 transitive project pairs. Six source modules were added or changed. The compiler also rebuilt the two existing clients StopQualifiedMain and TrailerAdmission. The native executable and all production modules come from the verified 878d build. [Compiler graph](whole.json.gz) · [Build inputs](fresh-inputs.json.gz) · [Kernel replay](kernel.log) · [Axioms](axioms.txt)

| Root | Modules | Physical lines | Nonblank |
| --- | ---: | ---: | ---: |
| StopQualified | 149 | 31,798 | 28,535 |
| StopQualifiedMain | 151 | 31,871 | 28,600 |
| StopTail | 151 | 31,900 | 28,632 |
| StopTailMain | 155 | 32,031 | 28,748 |

The widened witness adds 203 physical lines over the plain 878d witness. It derives that the emitted bytes consist of the corrected body followed by the exact input suffix. The original public roots remain available. The 31 source classifications and twelve ordinary output controls were also reproduced. [Full measurements](cost.json) · [Source and control scope](../README.md)

From this directory, use the verified plain scan-free proof stage, its matching native product and binding receipt, and a fresh destination. The runner selects overrides by source digest and checks the actual compiler imports and artifact facets for every consumed project module.

```sh
python3 portable.py --sdk "$SDK" --parent-stage "$PLAIN_STAGE" \
  --parent-graph ../../verification/whole.json.gz --product "$LEAN_878D" \
  --native-receipt "$RECEIPT_878D" --sources ../source --out "$FRESH_STAGE"
LEAN_PATH="$FRESH_STAGE/bound" "$SDK/bin/leanchecker" --verbose \
  StopQualified StopQualifiedMain StopTail StopTailMain
```
