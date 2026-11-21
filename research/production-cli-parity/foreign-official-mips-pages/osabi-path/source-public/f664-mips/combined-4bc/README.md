# Exact MIPS promise on combined 4bc

The actual `4bc35930cc1f1eb8444ff2638968e3aff8b80a39` product carries the
previous MIPS `GroupDispatch.source_main` and `linux_sysv` statements unchanged.
There are no source-qualifier, theorem-API or proof-source changes from the
parent f664 receipt `ea309bee6`. The original source computations still imply
actual selected Main success and the same emitted-file observations within
that bounded profile. This is not a claim about all MIPS originals.

The complete shared donor was independently rehashed: 194 records, 820 source
and compiled facet hashes, and 419 recorded edges. Of the 83 MIPS proof modules,
33 lie in the reverse dependency closure of changed public, private, server or
IR facets. All 33 were strictly recompiled; 50 unchanged proof artifacts were
reused only after complete direct-facet identity checks. Comparing public
`.olean` alone would have selected only eight rebuilds, so it was insufficient
for this audit. The final 225-node graph independently checks actual compiler
imports and all resolved dependency hashes; `GroupMain` passes leanchecker.

All 32 actual Main calls match the f664 baseline log byte for byte: 24 complete
publications and eight object7 refusals with unchanged original and sentinel
files. These cover genuine and differing-order inputs, byte7/byte8 object
controls, Linux/SYSV, both path modes and both argv orders. No native or product
build was performed here. The f664 proof modifications are exactly those
recorded by the parent receipt; no old runtime body was introduced.

| Complete actual MIPS process cone | Modules | Physical | Nonblank | Edges |
|---|---:|---:|---:|---:|
| f664 | 224 | 38,370 | 34,599 | 479 |
| 4bc | 225 | 38,229 | 34,492 | 481 |
| Difference | +1 | −141 | −107 | +2 |

`bindings.json.gz`, `affected.json`, `reuse.json` and `borrowed-audit.json`
record the source/facet and rebuild boundaries. `replay.py` fetches the exact
small parent packet from durable Git, substitutes this product ledger, and
uses the unchanged 83 proof sources. It verifies 710 consumed original product
source/facet hashes and the whole 225-module graph, checks the kernel and reruns
all 32 actual Main controls. It self-cleans and builds no product/native code.

```sh
python3 replay.py --repo /path/to/research-repo \
  --sdk /path/to/lean-4.29.1-linux_aarch64 --lib /path/to/4bc/lean
```

The final runner verification reused the already checked proof tier via
`--proof-tier`; the default performs a fresh 83-module proof-only rebuild.
All source applicability and ordinary IO boundaries of the parent remain
explicit. In particular no future checker, writer success or target read
was added as an input condition.
