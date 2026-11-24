# Nix libpng path erasure and fixed file reads

Pristine Nix libpng-apng 1.6.59 used two RUNPATH directories. One provided zlib 1.3.2 and one provided glibc. A fresh C process decoded pixel 112233ff and glibc identified the zlib supplying the relocated inflate call. Restricting SHRINK to the glibc directory, or removing RUNPATH, selected Ubuntu zlib 1.3. A subsequent REPLACE with the absolute filename of Nix zlib 1.3.1 selected that library. Every successful combination decoded the same pixel.

The original dynamic string pool occupied 6,326 bytes at offset 12936. The original DYNAMIC occupied 608 bytes at offset 260112. Counts below measure byte differences at those original offsets after each upstream command.

| Upstream operation | Original string pool, bare | Original string pool, flagged | Original DYNAMIC, flagged |
| --- | ---: | ---: | ---: |
| SHRINK with both directories useful | 0 | 0 | 0 |
| SHRINK to glibc | 103 | 103 | 0 |
| REMOVE | 0 | 0 | 106 |
| SHRINK to glibc plus REPLACE | 6321 | 103 | 9 |
| REMOVE plus REPLACE | 6321 | 0 | 110 |

Upstream wrote the shorter search path into its original slot in both flag modes and left 58 X bytes after the new terminator. REMOVE compacted the live DYNAMIC rows in place, leaving the string pool untouched. The later REPLACE moved the pool. There the old-section flag preserved the bytes present **after** the path operation. The path printer printed the original path before either edit, and the NEEDED printer emitted the dependencies before replacement.

An upstream BUILD on the pristine file supplied one identical cache-bearing input to all editors. The live PT_NOTE descriptor and named note agreed on each successful result. Identity SHRINK kept the descriptor. Changed SHRINK and REMOVE discarded it. Upstream rebuilt a three-entry glibc descriptor on either producer's changed file. The pixel continued to use Ubuntu zlib 1.3.

The candidate b0aad57c accepted all 16 requests on the same inputs. Earlier Lean c0cd89c7 refused the six changed flagged requests after printing the original path, retaining the destination sentinel. For each newly accepted flagged operation the candidate emitted exactly the earlier Lean **bare** bytes, including the compounds with REPLACE. It matched upstream's counts for original .dynstr in every flagged case. DYNAMIC representation differed in the compound cases. The resulting providers and pixels agreed.

Both Lean commands refused an ordinary cache rebuild on their byte-identical restricted SHRINK result (SHA-256 78a620b1125585b6a38b12e146f144c2440f4146afdc5ffe5548d0bb668f0962), reporting `unsupported cache section directory` and preserving the destination. This also occurred through the previous bare command; admitting the flag exposes the same output. The receipt records all three builders on each producer's result.

Run `python3 nix.py PREVIOUS CANDIDATE UPSTREAM receipt.json.gz REPO_ROOT`. The pinned C++ executable was compiled with `c++ -O2 -std=c++17 src/patchelf.cc` from upstream 2b4b49d36b62690860414dd127f567be4f1f3208. [Replay](nix.py) · [Machine results](nix.json.gz)

## Final conditional check

On all 16 requests, frozen candidate 750562f5 matched b0aad57c's files, streams, original byte windows, provider choices and cache rebuild outcomes. Two additional flagged commands started with a no-change SHRINK on pristine Nix libpng. A later REPLACE switched inflate to Nix zlib 1.3.1. A later first BUILD kept Nix zlib 1.3.2 and published one mapped descriptor. All four editors decoded pixel 112233ff and retained the complete original string pool. Each additional command emitted byte-identical results across c0cd89c7, b0aad57c and 750562f5. Two fresh runs reproduced the final receipt. [Final comparison](final.json.gz) · [Replay](final.py)
