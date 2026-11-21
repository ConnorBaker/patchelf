# Public command theorems on c326f2ba using the native build's imports

On product `c326f2bad8e2cdefff446e7c8ed096d463d9a195`, the three source-qualified ordinary/grouped package commands and the two i386 source families compile against exactly the same 156 product interfaces used by the native build. All 170 research source digests match the [b61 public graph](../on-b61d/README.md). The public statements, source qualifiers, and default-false cache proof therefore carry over with no client changes. [Actual compiler bindings](bindings.json.gz) · [Source and artifact comparison](measure.json)

The sole changed product source is `Patchelf.Elf.ClassCacheInvalidation`. Its eight additional lines enter the dependency closure of the public commands. On the enabled cache-removal branch it permits clearing the target of an empty REL or RELA section that refers to the removed cache section, while retaining the other fields read from that header. The default branch still computes the previous cache operation for every source, proposed output, and alternative. A kernel-checked `rfl` equation records this fact. The three SET command theorems keep their original applicability assumptions.

| Actual transitive caller | Modules | Physical lines | Nonblank | Direct imports |
|---|---:|---:|---:|---:|
| Normal Main | 143 | 33,323 | 29,861 | 335 |
| Three public commands and library | 287 | 45,508 | 41,163 | 667 |
| Including both i386 families and case drivers | 326 | 47,702 | 43,217 | 736 |

The prior b61 public graph used direct-compiler product interfaces. Here the external modules were compiled once against the complete normal Lake product. The overlay contained links to the actual normal source and compiler artifacts. It contained no additional compiled product. The audit checked every externally selected artifact and each of the 156 normal transitive setup import sets. The compared manifests include the project's independent edge measurements on all 326 modules. [Verification program](verify.py)

The selected kernels include `ThreeCommands`, `PackageCommands`, `GroupMain`, `PublicFile`, `Standalone`, `PublicFamily`, `WidthPublication`, `CrossedCommand`, `CrossedSource`, the library umbrella and the all-inputs default-cache equation. The existing literal drivers exercised 32 grouped MIPS, ten ordinary MIPS, and eight ordinary i386 invocations. In the latter, four source-qualified outputs matched, two additional commands succeeded outside the qualifier, and two refused. The source checks also exercised six ordinary MIPS refusals, nine i386 width cases and six changed-ABI cases. These controls use the Lean Main entry and the selected product interfaces. The independent native owner ran the ordinary upstream and project suites on the linked executable. [Grouped MIPS results](grouped-mips.log) · [Ordinary MIPS source decisions](ordinary-mips-source.log) · [Ordinary i386 hashes and diagnostics](ordinary-i386.json)

To reproduce the public graph, supply the checked native product source and Lake output from one c326 build, its normal bindings ledger and the matching Lean 4.29.1 SDK. The command recovers the 170 external sources from Git, uses the product artifacts in place, and compares the rebuilt proof manifest and finite observations.

    python3 replay.py --repo /path/to/patchelf --product-lean /path/to/product/lean --native-bindings /path/to/native/bindings.json.gz --sdk-bin /path/to/lean-4.29.1/bin

The native SHA-256 is `08fab0861f3363a70dd0646ae4ba89a1cf9a169a5fd120b91aa2bffe189ccbcd`. Its normal-build receipt is `3c143aead5e273d2d483dc1ad1133149ee77de3e`. [Native build, focused empty-relocation tests and named regression suites](../../../../../../option-reachability-67896975/current-ff2-ad5f/dedicated-invalidation/native-c326/README.md)

All 156 normal Lake module interface hashes differ from the b61 **direct compiler** interfaces. Nevertheless every one of the 170 newly compiled external interface hashes equals its b61 predecessor. Their imported artifact hashes were checked again under the new producer. Between the **matched normal Lake builds** of b61 and c326 only the cache helper's interface, IR and server facet changed among the 463 imported artifacts. The first kernel invocation could not enumerate the symlink-only product umbrella from the research directory. The final checker search path includes the underlying normal Lake library and Cli directories as well as the overlay; the selected files have exactly the same hashes.
