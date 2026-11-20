# Fresh SONAME allocation on ARMhf and s390x

The source criterion admits a genuinely new byte spelling on two unmodified Debian libz DSOs. With `--set-soname libz-0123456789abcdef.so.1 --output DEST input.elf`, the frozen production command extends the original string-pool LOAD into available file backing, copies the existing pool, appends the spelling and updates the dynamic and section declarations. The dynamic table stays at its original file location. The actual ARMhf pool moves from file offset 3,316 to 67,816. On s390x it moves from 4,416 to 119,268. The resulting files have 132,760 and 125,304 bytes respectively. The public setter and both linked and runtime observers reopen those exact output bytes. [Normal source and output hashes](expected.json) · [actual source classifications and reopened values](expected-qualification.txt)

The proof connects the existing production allocator to the ordinary IO command. `readPublishing` checks the source and proposed field assignments. Its success, the actual input-file read and the raw operating-system argument resolution imply that ordinary `main` performs the production publication action on the computed output. The conclusion also describes the actual pure setter, ordered dynamic strings in both roles, retention by the production relocation observer, and both independently reopened version-definition interpretations. The version readers start from the output's own section link and runtime table/pool tags. This family uses common physical source owners. The independent stored replacement theorem also admits physically split owners. The controlled equation for IO keeps all errors and permission side effects of normal publication. [Executable source theorem and closure](../fresh-allocation-closure/) · [stored-source theorem](../stored-source-law/README.md)

## Which assumptions affect the result?

* Making only the original pool-owning LOAD writable excludes these files from the no-shift allocator. With the entirely new spelling, the real command refuses and leaves the existing destination untouched. This illustrates a placement policy. It gives no general obstruction to a different realization.
* Changing the build-ID NOTE into a mapped NixOS resolution note excludes both architectures. Changing just the type by one from that value admits both. The promoted source check derives the output cache decision from source windows, planned metadata and byte framing. The actual ordinary command also enforces this application policy.
* Moving the ARM REL declaration over the active DYNAMIC fields makes the command refuse because the actual relocation bytes would change. Starting the same extent 104 bytes later admits the operation. The proof requires source clearance for the retained relocation payload.
* Each of the five admitted outputs has precisely the expected ordered strings in each elected role. Both version observers keep 524 record bytes and 28 auxiliary name occurrences. Changing just the old literal versus the newly selected copy distinguishes a numerical re-read from reading the stale physical pool. Source and output identity and every initial destination sentinel are checked by the generator. [Original controls and classifications](expected-qualification.txt) · [generated mutations](cases.py)

The source profile requires an existing last SONAME, a direct foreign ET_DYN source with coincident table/pool owners, the supported no-shift geometry, a NUL-free visible request and readable GNU definitions and relocation observations. The generalized `setClassSoname` production definition has other branches for already-satisfied, stored and absent requests. These files and this theorem exercise its fresh-spelling branch. The proof does not reduce the existing writer. The older stored and identity families retain their distinct source criteria. [Production and proof comparison](../stored-source-law/direct-role-sharing/README.md)

Use the exact cce725c4 editor (SHA-256 `6bac92f88244089447f354a1f4961ef95422b62010c07eb073695879becfa685`) and the original ARMhf and s390x libraries from the ordinary study. Each path below can include spaces. The output directory must be new. The ten generated command results must equal the committed report. Pass the generated table to the proof package's replay to run the classifier and reopen the accepted outputs.

```sh
python3 cases.py --editor /path/to/cce/patchelf \
  --arm /path/to/armhf/libz.so.1 --s390x /path/to/s390x/libz.so.1 \
  --out "/path/to/new cases"
```

[Inputs and guest toolchains](../ordinary/README.md) · [compiler, axiom, dependency and source-cost records](../fresh-allocation-closure/)
