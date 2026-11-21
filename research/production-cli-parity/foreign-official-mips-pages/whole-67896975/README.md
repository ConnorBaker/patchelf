# Appended MIPS path requests on the complete historical suites

All 155 verdicts on source `67896975a823993303f750a1063d51f8bfccc455` match its predecessor `c6c9dc6c4f3c452ec108cc8629dccb12fbd0ecbd`. The normal native executable has SHA256 `de69fd0d6db8d2c6da079b6148e3cd8cf9f0260c88e46dda50d69bba8ed40e01`. The official fixture build was regenerated at the previous private source and build coordinates. All 63 top-level file digests match the predecessor run, including every one of the 58 ELF files. The independently generated local hello executable's digest matches too. Only the new editor was rerun. [Predecessor comparison](../whole-c6c9dc6c/README.md) · [Full digests, logs and verdicts](results.json.gz)

| Corpus | Pass | Fail | Skip |
|---|---:|---:|---:|
| Upstream `2b4b49d36b62690860414dd127f567be4f1f3208`, including the separate original invalid-ELF script | 65 | 0 | 9 |
| Historical local `d9e544f6e1f3d6e0edfe962345efbe9e81490602` | 79 | 1 | 1 |
| Revised case 60 and source-tracked case 61 | 2 | 0 | 0 |

Upstream skips five x86-64 layout scripts, two scripts whose host fixture lacks MIPS_RLD_MAP_REL, one requiring ELF32, and one dependent on a linker moving VERDEF. Seed 20261119 yielded 25 successful property trials and six skips. The historical local failure remains the class-placement diagnostic expectation. The local version-section test skips on this linker. Revised placement case 60 comes from `608d6f6dfcf3549ed7ead9c847b8867c65ab319f`. Strengthened program-role case 61 comes from the tested revision. Both passed separately. The reference C++ editor has SHA256 `48efde6a0b19fe6d6f371f770f2a67323b5c656fdb0cc93ea1217b3903ab4261`. The two original MIPS scripts still skip on the AArch64 host, so the separate guest tests establish the changed behavior for appended requests. [Exact test runner](compare.py) · [Per-script results](results.json.gz)
