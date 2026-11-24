# Applying the PowerPC table placement policy to the whole editor

The globally translated program-header offset made an ordinary PowerPC package pass. It also changed an i386 process outcome on an input that the selected editor already handled. The guest library in this test calls `getauxval(AT_PHNUM)` at startup. It exits 10 when there are ten program headers and otherwise lets the normal application print `Hello world`. It is an explicit consumer of the count. Unmodified i386 glibc and the original application, without this consumer, ran on all emitted files. [C consumer](count.c) · [Ordinary commands and guest runner](i386.py)

| Original file and operation | Selected d6a76f2b0 | Candidate e595c132 |
|---|---|---|
| Untouched i386 executable | 8 headers, exit 0 | Same original |
| SET-INTERPRETER only | 9 headers, exit 0 | 9 headers, exit 0 |
| SET-RPATH on the **exact selected intermediate** c144b3d3… | 9 headers, exit 0 | 9 headers, exit 0 |
| SET-INTERPRETER followed by SET-RPATH from the original | 9 headers, exit 0 | 10 headers, exit 10 |

The compound command requested a 3,706-byte path. Adding an interpreter print changed stdout as requested and emitted identical bytes on both policies. The changed first operation supplied a different file to the second operation. The successful behavior of SET-RPATH on the earlier file therefore cannot establish the compound result. [All paths, fresh readbacks, hashes and observed exits](result.json.gz)

Official upstream seed 2085591 returned 53 passes, 12 failures and ten skips against 52/13/10 for the selected Lean editor and 65/0/10 for C++. Only the ordinary PowerPC script changed verdict. A separate comparison ran both Lean commands on the same original at each of 147 invocations. All statuses, stdout, stderr and modes agreed, and both edited programs returned 42 at each of 97 successful edits. ADD-NEEDED and SET-RPATH each emitted different valid bytes once. [Upstream’s exact guest and property](https://github.com/NixOS/patchelf/blob/2b4b49d36b62690860414dd127f567be4f1f3208/tests/property-rewrite.sh) · [Same-input wrapper](property_pair.py)

The unmodified maintained suite stopped in `program_headers.py` because the new PHT begins 64 bytes inside the new LOAD. The prior policy started both at the same file position. A diagnostic continuation evaluated the original assertions and recorded nine mismatches. Two geometric assertions failed in each of the PIE and non-PIE cases. Both actual loader/BSS/provider guests returned their requested 29. Five exact i386 sequential size/count assertions failed. All other evaluated assertions held, including the original page-tail and count-bit guest tests. This continuation, including 98 QEMU processes and ten NAR scans, is recorded separately from the failing ordinary suite. Installed Nix hello and Conda zstd ran with short and long new loader paths, and the DEBUG-edited libzstd round-tripped 15,000 bytes. [Complete comparison](result.json.gz) · [Source and PowerPC-specific results](../README.md)

Run `python3 -B i386.py ORIGINAL_I386 SELECTED ALTERNATIVE` with the QEMU i386, sysroot, Clang and LLD environment used for the maintained comparison. The linked fixture uses the distribution's ABI-matched 32-bit glibc. [Full-suite tool and reproduction instructions](../../../../../raw-provider/component-split/whole-suite/README.md)
