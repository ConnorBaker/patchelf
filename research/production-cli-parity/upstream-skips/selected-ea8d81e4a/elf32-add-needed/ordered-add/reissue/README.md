# Repeated dependency addition

The selected executable b192 can add multiple dependencies in one invocation. The recorded eight follow-up invocations refuse. Repeating the command must prepend the normalized request again, even when that name already occurs. For the compiled i386 client, the program starts again and enumerates the dependencies through both the original address embedded in its text and the loader-selected PT_DYNAMIC. A separate client may remember a table address from an intermediate edit. That last requirement needs an explicit observation context. [Selected command](../registered-batch/on-b192/README.md) · [Actual three-edit discriminator](historical/README.md) · [Independent restarted clients and refusal controls](client-review/README.md).

At `97020d580cd5c37e57f060c0380436251e41cdc1`, the ordinary Lean Main produces the following files. The first three requests are foo, bar, foo. The fourth through eighth alternate bar and foo. The table gives physical file lengths in bytes. Starting each chain from its third output, the root reviewer invoked the ordinary Main separately on every predecessor. The driver is [Depth.lean](Depth.lean). For this trial the third outputs used as inputs have SHA-256 digests ac9bb511a20fd5c89216c1630aa9defc2d8d9fd1ad931b54edbae41af24c5e77, 013dfb9c7e488ee96a38d614638cdb9b288ac71f32ebd6121f7ca24c15576356, and 7d71b5f1d8f89fddadbaa32c47e3fd629c0fb0692c61a989cb67307550593131 respectively.

| Original | Third | Fourth | Fifth | Sixth | Seventh | Eighth |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Ordinary executable | 8,068 | 16,260 | 32,644 | 65,412 | 130,948 | 262,020 |
| Compiled enumerator | 16,376 | 32,760 | 65,528 | 131,064 | 262,136 | 524,280 |
| Stripped enumerator | 3,776 | 7,872 | 16,064 | 32,448 | 65,216 | 130,752 |

For the third outputs we separately read the table addresses elected by each preceding file and the current file using the independent case70 reader. All four addresses in each chain read foo, bar, foo, libc. The fourth through eighth measurements establish normal command success and length. The sparse branch in `git show 97020d580:lean/Patchelf/Elf/OrderedAdd.lean` sets the second backing offset using the rounded whole source length, then copies the prefix from zero through the end of the old writable segment. This explains the rapid growth in these chains. Compare reusing detached backing and placing a copy of just the elected pages at a congruent offset. Recheck all affected page origins, rights, dependency reads and package starts on each actual output. The requested dependency sequence imposes no doubling rule.

A fresh build of upstream `2b4b49d36b62690860414dd127f567be4f1f3208` using its three tracked source files and `g++ -std=c++17 -D_FILE_OFFSET_BITS=64 -O1` produced binary SHA-256 `27c9e2da8ef9f9600027d0966be815fb0f4b29de6939bde09233796825313829`. On the three original files from the [digest-addressed package](../registered-batch/on-b192/README.md), all 24 separate upstream commands succeeded. At every step the independent case70 reader recovered the requested sequence through the header-selected table.

| Upstream output bytes | First | Second | Third | Fourth | Fifth | Sixth | Seventh | Eighth |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Ordinary executable | 7,516 | 11,612 | 15,708 | 19,804 | 23,900 | 27,996 | 32,092 | 36,188 |
| Compiled enumerator | 7,880 | 11,976 | 16,072 | 20,168 | 24,264 | 28,360 | 32,456 | 36,552 |
| Stripped enumerator | 6,908 | 11,004 | 15,100 | 19,196 | 23,292 | 27,388 | 31,484 | 35,580 |

The initial sizes partly favor the Lean trial, while on each of these inputs the upstream file grows by 4,096 bytes per subsequent command. At the eighth upstream output the fixed-address Python reader could not recover a table with a usable STRTAB. The guest behavior for the first three upstream outputs is recorded separately in the [client comparison](client-review/README.md). Each size measures an ordinary published file, independent of allocation counts or apparent resident size.

The resident-backing trial at `0b72adfbf` changes the placement policy. The root reviewer ran eight successive ordinary Main commands starting from each compiled original. At every step, the independent normal reader recovered the alternating dependency sequence at both its fixed source address and the current PT_DYNAMIC. Each LOAD satisfied file bounds, file-size-to-memory-size ordering and the declared address/offset congruence. The compiled output sizes were 4,088 bytes after the first edit and 8,184 at each later step. The stripped sequence was 3,116, 3,436, 3,776 and then 7,872 bytes from the fourth through eighth steps. The eighth output digests were d7b3f2fc1ef0e33ffab94b70b6a11742c138f9a3923a5f0238f2044211e7373a and d308683bb5d74417bfc13827a7229d9bbe7e2bb417939296029d8ac4e0d967b8. These measurements are finite Main executions. The public theorem re-elects the source RELRO base per invocation and certifies a read at its original address and bound on the resulting file. Carrying one observation through multiple certified invocations requires identifying that reader across the intermediate files. [Constructor, proof, nine certified outputs and 144 guest runs](resident/README.md) · [Optional external-reader comparison](context/README.md).

## Mixing dependency operations

The c5b5 normal native executable has SHA-256 `067601fe6bf08e48011667eed3a5ceebbdb197ee18c867fd518e5008cb175f9d`. Starting from each compiled original, root added foo, then bar. Both ordinary REMOVE foo and REPLACE foo→bar returned success. Starting each resulting file under the stock i386 glibc loader with eager binding produced the following two lines, modulo the labels. Foo/bar here denote libfoo.so/libbar.so.

| Subsequent command | Fixed compiled address | Current PT_DYNAMIC |
| --- | --- | --- |
| REMOVE foo | bar, foo, libc | bar, libc |
| REPLACE foo with bar | bar, foo, libc | bar, bar, libc |

The unstripped and stripped programs agree on this discrepancy. The independent initial-image reader also sees it for REMOVE bar. A SET of `$ORIGIN` refused on both and left the destination sentinel intact. On the selected b192 native, a single ADD foo on the unstripped client followed by REMOVE foo already publishes different readings (foo, libc versus libc). Its one-ADD-then-REPLACE trial instead refuses with `version-table observers require allocating writer`. Thus extending repeated ADD tests alone would miss an existing cross-operation defect. A dependency action must specify ordered name changes for each enrolled real reader and certify the file actually published by each pertinent ordinary command. The current repeated-ADD theorem and suite measure a narrower result.
