# A certified RPATH edit changes the child of an unchanged direct provider

The unmodified `Apply.lean` at `83a98b768` accepted the original main executable and emitted a single byte change, 29→15 at file offset 64896. Both linked and loaded path readers re-elected `$ORIGIN/../lib` in the published program. The three-object package was moved before executing the original and edited mains. The competing `LD_LIBRARY_PATH` directory contains **only C**. The main's direct B has the same package identity on every successful launch. Its child's mapping and code depend on the tag in the main.

| B's path | Competing C | Source main RUNPATH | Edited main RPATH |
|---|---|---|---|
| Absent | Available | external C, 22 | package C, 11 |
| Absent | Absent | startup failure, 127 | package C, 11 |
| Own RUNPATH to a different private directory | Available | external C, 22 | external C, 22 |
| Own RUNPATH to a different private directory | Absent | B's private C, 33 | B's private C, 33 |

With pathless B, withdrawing package C after the edit makes the process use the external C if present, or fail if absent. With B's own RUNPATH, withdrawing its private C and clearing the environment makes **both** mains fail despite the other package C remaining in the main's directory. Sixteen launches check these positive and negative cases. B and C are distinct regular files with unique SONAMEs in the dependency chain; the successful process reports the actual mapped filenames using `dl_iterate_phdr` and the value returned by B's call into C. Startup failures are checked for the requested child SONAME. There is no preload or audit.

This confirms the earlier A→B→C example in `research/denotation/denotational-redesign/CONSUMER-BOUNDARY.md` on the actual certified edit. The installed glibc 2.44 source, `elf/dl-load.c:2028–2090`, tests whether the requester has RUNPATH before walking its loader ancestry for RPATH. It tries the environment before the requester's RUNPATH. [Exact installed source and loader hashes](../../../normalize/selector/resident/source.json)

For a request that enrolls only the direct B, the example is compatible with the proved main-file effect and unchanged B selection. For a request that additionally **retains** the identity of C, the edit violates that requirement in the competing-directory case. For a request that **wants** both package providers, it achieves that outcome with pathless B and the package C present. The applicable obligation is on the affected requester's actual search and available/resident providers under the elected environments. Requiring all child requests to change, or treating local RPATH as a guarantee for every descendant, would exclude the own-RUNPATH control or assert its opposite. These are measured package outcomes, not an extension of the Lean theorem to the system loader.

[Replay](replay.py) uses the immutable constructor sources, uses the shared product builder to restore and authenticate the 17 required 912 modules from Git, checks the Package kernel and invokes Apply itself. It creates and removes the upper interfaces, C fixture, moved package and competing directory in one temporary directory. Run `python3 replay.py SDK_BIN` with the Lean 4.29.1 SDK bin directory, or `python3 replay.py LOWER SDK_BIN` to reuse a verified prefix. The [SDK-only replay receipt](cold.json) identifies the checked output. [The recorded observations](results.json) include the exact emitted change and child/provider file identities.
