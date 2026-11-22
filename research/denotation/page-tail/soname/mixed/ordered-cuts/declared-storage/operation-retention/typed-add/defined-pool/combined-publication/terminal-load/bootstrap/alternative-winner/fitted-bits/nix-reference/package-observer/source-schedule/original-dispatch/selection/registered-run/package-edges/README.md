# Two valid RUNPATH edits give different Nix references

We registered the same 63-byte glibc memory window and the absence of the libseccomp hash on a GNU AArch64 DSO. Its old RUNPATH contains a second eligible store path, Nix glibc. The request drops that directory. The DSO has no NEEDED entries and its `stub` export returns 42. A 96-byte string of As supplies a stored replacement and keeps the complete registered window inside an unchanged part of the string. This artificial naming isolates the choice of representation. [Source generator and native reading](replay.py) · [Exact ELF hashes and daemon results](results.json).

| Writer or enrolled change | Live RUNPATH after SET | Native stub | Eligible Nix glibc edge |
| --- | --- | ---: | --- |
| Original input | Stored prefix followed by the Nix directory | 42 | Present |
| Upstream master at 2b4b49d36 | Stored prefix | 42 | Absent |
| Earlier ordinary-first Run, enroll libseccomp | Stored prefix | 42 | Absent |
| Typed-first Run, enroll libseccomp | Stored prefix | 42 | **Present** |
| Typed-first Run, enroll Nix glibc | Stored prefix | 42 | Absent |

The complete 63-byte reading at virtual address 580 agreed on every input and output. The originally enrolled libseccomp hash was absent throughout. The earlier ordinary result and the pinned upstream result agree byte for byte. The typed-first file redirects the index to an existing spelling. Its unused old string still contains the other hash. Actual Nix registration of this file records the glibc edge when glibc is eligible. Rebuilding the identical package bytes with that store path excluded from the builder’s inputs gives the same NAR and no edge. Enrolling the glibc hash in the typed Run instead makes it write the exact earlier ordinary file. [All byte comparisons, register queries and derivation inputs](replay.py) · [Upstream obsolete-string cleanup](https://github.com/NixOS/patchelf/blob/2b4b49d36b62690860414dd127f567be4f1f3208/src/patchelf.cc#L1905-L1937).

The ELF caller’s RUNPATH, registered window, callable export and one forbidden hash do not determine the second package edge. A deployment specification can enroll the relevant obsolete references in its own build context. Preference among already accepted realizations also matters for upstream compatibility here. We have a separate case in which the ordinary edit fails and the stored edit preserves a live object. [Earlier successful alternative after a no-clobber refusal](../../../../README.md) · [Migrated client and cost](../README.md).

Run `python3 -B replay.py SDK_BIN ORDINARY_RUN_TIER TYPED_RUN_TIER` from this directory on GNU AArch64 with the Nix daemon and the recorded target store path available. The replay authenticates the complete transitive project facets for both Run clients, builds the pinned C++ command, invokes both Lean commands and reads the outputs before and after packaging. Temporary files are removed on exit. The Nix daemon retains the registered store objects without adding output links.
