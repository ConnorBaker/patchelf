# Ordinary suite on e77f5b86

The one-pass section-header rewrite passed 65 upstream and 80 local scripts on Linux AArch64, with zero failures. Nine upstream scripts and one local script skipped. Every script’s status matched 47a03cba. All recorded ABI, compound-edit and guest observations also matched, including the emitted file hashes. [Build, exact omissions and counts](summary.json) · [Full logs and commands](results.json.gz)

Relative to 47a03cba, the only production source change is in ResolutionCache.lean, with 31 lines added and 44 removed. The new implementation computes the transported sh_info while copying its section-header row and checks the selected reads at that field. The original scripts exercise ordinary cache operations. Root separately exercised the newly admitted alias case and its native guest. [Preceding suite and scope](../whole-47a03cba/README.md)

| Check | Recorded result |
|---|---|
| 74 scripts from upstream 2b4b49d, including direct invalid-ELF check | 65 passed, 0 failed, 9 skipped |
| 81 archived local scripts | 80 passed, 0 failed, 1 skipped |
| Rewrite property, seed 20261119 | 25 passed, 0 failed, 6 skipped in 31 attempts. Entire log matches after normalizing its temporary directory |
| ABI, compound, native APT and raw-byte ARM and s390x controls | All recorded fields equal |

The native executable SHA-256 is 0504004d1c78ab556135465eed3b9347d1a53a1cf2787e9210c8de76e62992a6. The launcher checked its digest and exact Git source before starting. Root supplied 19 freshly built modules and 98 inherited modules with 7,083 compiler bindings. The completed suite receipt SHA-256 is df6d3f9891a377c7108f81d40b72a9d15af6bd799f69170fcecd5aa6c5ed6f87. Both products used identical upstream scripts, initial fixture hashes and tool versions. All local case digests and runner sources also matched after substituting the candidate pathname. [Field comparison](compare.py) · [Retained evidence](results.json.gz)
