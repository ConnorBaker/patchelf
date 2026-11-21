# When the upstream VERDEF relocation test actually exercises the selected editor

The ordinary suite's `verdef-relocate` remains a **skip** on the recorded default AArch64 toolchain. The same unmodified upstream shell script **passes** on both editors when its LLD compiler additionally places an empty, allocated section inside the file interval of the version definition table. The archived editors were used directly. The selected source is cf186a435 (31d92f8f executable SHA-256 `08fab0861f3363a70dd0646ae4ba89a1cf9a169a5fd120b91aa2bffe189ccbcd`), and the reference is 2b4b49d3 (C++ SHA-256 `48efde6a0b19fe6d6f371f770f2a67323b5c656fdb0cc93ea1217b3903ab4261`). [Native identity and prior suite](../../../byte-roundtrip/native-31d92/README.md)

| Toolchain for the literal script | Selected Lean editor | Upstream C++ |
|---|---|---|
| GCC 13.3, default/BFD/gold available | 77, no version definition moved | 77, no version definition moved |
| Same, with unmodified LLD 19.1.2 available | 77, unchanged even on LLD | 0, LLD moved VERDEF from 0x2003d8 to 0x1f0450 |
| Same, with the LLD regression executable linked with the interior empty section | 0, LLD moved VERDEF from 0x2003d8 to 0x240000 | 0, LLD moved VERDEF from 0x2003d8 to 0x1f0450 |

The arranged compiler leaves the upstream C, version map, requested 205-byte search path, shell assertions and normal editor invocation intact. It changes the input layout by linking an empty assembler section and applying a linker script. No selected-suite count changes. All 22 produced executables across the six script invocations were independently reconstructed from the corresponding compiler arguments, compared with the actual script outputs, then executed with a constructor that calls the exported function through glibc's versioned lookup. This checks the executables on paths where the test itself returns before checking the edited program.

**Two implementations of one exported symbol.** On a second executable, the old version of exported_api returns 41 and its default version returns 42. Both linker scripts place a zero-length SHF_ALLOC/PROGBITS section with no symbol of its own. The interior placement is four bytes into the 84-byte definition table. The control places it exactly at the end. Both inputs were produced directly by LLD.

| Empty marker placement | Original DT_VERDEF | Selected after SET | Upstream after SET |
|---|---:|---:|---:|
| Four bytes into the table | 0x2003f4 | 0x240000 | 0x1f0470 |
| At the exclusive end | 0x2003f4 | 0x2003f4 | 0x1f0470 |

On all six originals and edited programs, fresh glibc processes called `dlvsym` for MYAPP_1.0 and MYAPP_2.0 and received the corresponding 41 and 42. Asking for nonexistent MYAPP_3.0 exited 91; expecting the old function to return 42 exited 92. Each successful program printed 42 from main. The repository's actual version-section test reader was applied to each file: the addresses in its PT_DYNAMIC matched the allocated version sections, and their entire extents mapped to the right file bytes through PT_LOAD. VERDEF, VERNEED and VERSYM payloads and dynamic counts compared equal across each edit. The selected placement behavior here agrees with the code's strict interior test in GrowEOF.sectionOverlapsAny/rangeOverlapsSection, which can select a section containing the position of a later-starting zero-size section. This explains the measured placement without assigning the empty section a payload.

**Existing x86-64 input.** The older frozen GCC 13/LLD 18 x86 executable ran under the recovered qemu-user and guest glibc before and after both current edits, printing 42. The selected editor retained 0x200448; C++ moved the definition table to 0x1ff4b8. Both retained the checked mapped version payloads and counts. The older editor's user-mode startup failure is specific to that earlier executable and layout. [Frozen input and prior startup observations](../README.md)

Run `sh replay.sh RESEARCH_REPO CACHED_LEAN_SDK` with the pinned native cache, C++ reference, compiler and archived guest recovery kit. It reuses the upstream shell verbatim, compiles only the C/assembly test inputs, and compares the whole normalized report, including input/output hashes and each process result. [Complete results](report.json.gz)
