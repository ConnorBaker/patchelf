# Transporting the public command proofs across the ByteRoundtrip reduction

Product `31d92f8f1bf5b4beed9c188e993aeba9688fe685` removes 460 physical lines from `Patchelf.Elf.ByteRoundtrip`. The change reaches seven modules in the 326-module graph. All seven belong to the normal product. Every transitive compiler input for each of the 170 external modules agrees with its kernel-checked c326 record. The ordinary MIPS and i386 theorems, their source qualifications and the i386 width/ABI controls therefore retain the same evidence. [Per-client closure digests](transport.json.gz) · [Joined binding manifest](bindings.json.gz) · [Prior public kernel and command run](../on-c326/README.md)

| Consumer | Modules | Physical lines | Nonblank lines | Direct imports |
|---|---:|---:|---:|---:|
| Normal Main | 143 | 33,323 | 29,861 | 335 |
| Normal library | 64 | 22,345 | 19,944 | 203 |
| Three-command public client | 275 | 40,309 | 36,385 | 587 |
| Three-command client plus library | 287 | 45,048 | 40,715 | 667 |
| Including width and changed-ABI cases | 326 | 47,242 | 42,769 | 736 |

The verifier rehashed 156 current normal source files and their four facets, measured the 416 direct product imports with the selected compiler, and matched all 156 transitive Lake setup import sets. It recovered the 170 research sources independently from Git. The compiled external modules had been retired after the c326 verification. Their hashes and 320 direct imports come from that prior ledger. For each individual external root, the verifier compared a digest over every transitive source, interface, associated facet, direct edge and imported interface hash against c326. No extra product build or external graph compilation was required. [Verifier](transport.py)

The product reverse contains `ByteRoundtrip`, `OpAdapterPreservation`, `OpToElfFactor`, `OpToElfFactorGrow`, `OpToElfFactorGrowDynstr`, `GrowEOFDisjointOfBase` and the `Patchelf` umbrella. Five public interface hashes changed. The last two modules still depend on changed readings even though their interface hashes stayed equal. The kernel rechecked the seven actual normal modules. Outside the 326-module count, the small all-inputs equation for default-false cache publication also compiled and kernel-checked against the new normal tier.

The native owner established full executable byte identity with c326, including SHA-256 `08fab0861f3363a70dd0646ae4ba89a1cf9a169a5fd120b91aa2bffe189ccbcd`. The previous public command executions and c326 suite results remain attributed to their actual runs. New native mode/path/removal comparisons are in the independent normal build ledger.

To reproduce the transport, supply the normal product source, Lake artifacts, native binding ledger, and matching Lean 4.29.1 SDK. The prior public receipt is pinned by commit inside the verifier.

    python3 transport.py --repo /path/to/patchelf --normal-lean /path/to/31d92/product/lean --normal-bindings /path/to/31d92/bindings.json.gz --sdk-bin /path/to/lean-4.29.1/bin --output /path/to/empty-output

[Normal build, native byte comparison and regression transfer](../../../../../../byte-roundtrip/native-31d92/README.md)

The corresponding kernel command is `sh kernels.sh /path/to/lean-4.29.1/bin /path/to/31d92/product/lean`.
