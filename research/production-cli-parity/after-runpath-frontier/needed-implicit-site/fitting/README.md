# Replacing one dependency while retaining the loader’s relative relocation

On an i386 executable, both an old dependency spelling and the DYNAMIC index which selects it can be inputs to a relative relocation. The packaging operation changes the names resolved by DT_NEEDED and by version requirements. The guest also observes the relative relocation at startup. Choosing where to store a dependency has to satisfy both observations.

On the existing callback fixture a fresh spelling fits in the old space. When a live addend occupies the old spelling, the writer uses the shared pool placement and keeps the original index. With disjoint storage it writes the spelling in place. With an existing suffix it can change the index. These three ordinary CLI invocations select the requested dependency and execute with status 35. The independent fixture checks source, linked and runtime pool coordinates, the relocation, and that both names resolve to the same provider. A real versioned libpthread separately exercises the older stored route. Replacing libc.so.6 by its stored suffix so.6 updates both the dependency and the GNU version filename. A new filename lacking a stored representation is still outside that versioned profile and the CLI preserves the existing destination. [Independent compiler and guest control](../README.md), [paired outputs](earlier-fits.json).

The source-reverse build of intermediate `a62af7e7` verified 99 source inputs and 4,665 original import bindings, with ten fresh modules and 80 inherited. Its unconditional prior-stored-domain theorem describes the earlier behavior. An actual second guest reads the relocated DT_NEEDED index and subtracts its load bias. This guest starts with 9. The intermediate writer selects another stored spelling at index 2, which causes the edited guest to return 2. Source `06844895` considers the existing index assignment eligible only when the elected relocation operands are retained. It can write the new spelling at the old index and the guest returns 9. [Intermediate compilation](earlier-ancestry.json), [actual guest and ELF results](registered-native.json).

The ordinary string writer shares the same per-cell assignment for a RUNPATH and a dependency in source `75fda32b92d483f0b953b63d156e6d0c5643f8f6`. Each runtime view elects its own DYNAMIC, string pool and matching original spelling. An existing simultaneous assignment is tried first. In the fallback, the selected dependency spelling must occur exactly once among the active dependency rows in each elected view. Other dependency rows can remain present. Visible names and relative operands are read again after writing. Only the path-selected physical index is changed when it is the only cell needing an edit. Multiple physical cells can instead have different suitable indices.

| i386 source and requested action | Intermediate guest | Shared assignment guest | Observation |
| --- | ---: | ---: | --- |
| Effective pool and section pool coincide, replace libchoice.so with other.so | 88 | 88 | Source used provider 35 |
| Later LOAD maps the pool page elsewhere, same replacement | 35 | 88 | Both commands printed other.so |
| Distinct DYNAMIC words with the requested name at linked index 31 and runtime index 42 | 35 | 88 | Earlier writer produced indices 31 and 8, shared assignment produces 31 and 42 |
| Relocation uses the DT_NEEDED value word, replace xx/aaa with its stored alternative xx/bbb | 2 | 9 | Source used index 9, and both filenames resolve to the same provider |

The matched replays use actual binaries `c42e5b4c` and `28a4d8bb`. They are finite native observations. The compatibility theorem for the corrected stored route takes its explicit name and relocation checks. A source-only proof of useful selection across all these realizations remains open. Relative operands cover the supported Linux i386 initial-word model. Full symbol resolution, multiple matches of an allocating dependency substitution, arbitrary longer replacements and complete relocation scheduling remain separate obligations. The measured delta over the shared path-only `c98260a1` implementation is 68 physical lines across four existing production modules.

Generate the three underlying source families using the [NEEDED fixtures](../README.md), [page-shadowing provider](../../../runtime-relocation-origin/implicit/mapped-runpath/README.md), and [separate DYNAMIC indices](../../../runpath-runtime-refinement/shadow-provider/README.md). The replay writes into a new empty output path, checks the requested spelling and distinct raw DYNAMIC values and runs the real guest loader on each input and output.

```sh
python3 replay.py --needed NEEDED_DIRECTORY --mapped MAPPED_DIRECTORY \
  --distinct DISTINCT_DIRECTORY/source --before EARLIER_CLI --after SHARED_CLI \
  --qemu QEMU_I386 --sysroot GUEST_ROOT --out NEW_DIRECTORY
```
