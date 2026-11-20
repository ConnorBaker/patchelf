# Which dependency names does the command print?

For the upstream `--print-needed` command, the section DYNAMIC table and its string pool determine the printed byte strings. Four real executable fixtures exercise ELF32 and ELF64 in each byte order. Each admits two independent interventions. Redirecting only the section DYNAMIC to an aligned copy and advancing its first NEEDED offset by one drops the first byte from the section name. Redirecting only the section string pool to a copy and changing the first byte to `Z` leaves both tables' rows unchanged. The original runtime reader continues to observe the old dependency in all eight files. Upstream and Lean 091820a print the section name in every case. Runtime-comparison candidate 962f061 prints the original name. [Generator and readers](replay.py) · [Actual bytes, tool and source hashes](results.json.gz)

| Case, repeated in four class/byte-order combinations | Upstream C++ | Lean 091820a | Runtime comparator 962f061 |
| --- | --- | --- | --- |
| Section DYNAMIC offset 1, original runtime DYNAMIC intact | Alignment diagnostic | Silent empty success | Prints runtime names |
| Distinct, aligned section DYNAMIC | Section names | Section names | Runtime names |
| Distinct section string pool | Section names | Section names | Runtime names |
| Section table cleared, PT_DYNAMIC intact | Refuses | Refuses | Refuses |
| PT_DYNAMIC removed, section tables intact | Prints section names | Prints section names | Prints section names |
| Names containing `7a ff` or genuine `7a ef bf bd` | Prints exact bytes | Prints exact bytes | Prints exact bytes |
| Additional NEEDED row naming a suffix | Prints both in order | Prints both in order | Prints both in order |
| Print and replace in either argument order | Prints before replacement | Prints before replacement | Prints before replacement |

The twelve requests per architecture also include the unmodified control and an out-of-bounds NEEDED index. The two flag orders produce the requested replacement when an independent reader reopens the output section. On the PowerPC32 C++ outputs the independent runtime reader could not map the complete string span. That observation concerns the replacement writer. The sectionless test clears header references to the original sections while leaving their bytes in the file. [48 cases per executable](results.json.gz)

The executable interpreting these two views can share the string-offset and byte readers. Selection belongs to the consumer. A runtime dependency query serves a distinct purpose, and a projection of runtime names does not repair the upstream malformed-file diagnostic. Native execution and loader lookup are outside these command observations.

To repeat, run `python3 replay.py --repo PATH_TO_091820A --tool PATH_TO_EXECUTABLE --out FRESH_DIRECTORY`. The generator reads four committed fixtures, writes cases into an isolated directory, and verifies source content after every CLI invocation. The recorded C++ binary has SHA-256 `8fe26348404fa4c861580c5c1deae7cf6e28b873f126b70a3103c204c1b97c3d`, matching the full 091820a suite. An additional C++ binary, SHA-256 `48efde6a0b19fe6d6f371f770f2a67323b5c656fdb0cc93ea1217b3903ab4261`, produced identical records in all 48 cases. An earlier dynamically installed suite wrapper pointed to a historical Lean implementation and was excluded from both C++ comparisons. [Suite comparison](../../needed-owner-integration/README.md)
