# The registered file constructor on a relocated LLD application

The version-occurrence reader makes a real versioned executable eligible for the existing `Wheel.construct` file theorem. Before invoking the editor, the probe reads the untouched LLD-linked input, checks that the parsed test arguments equal `Wheel.args`, and computes the exact first-stage and final files. The actual command is quiet and in-place. [Constructor and file equation](../../../../../editor/proofs/WheelFile.lean) · [Argument order and IO premises](../../../../../editor/proofs/Compound.lean) · [Executable proof client](FileClient.lean)

```sh
patchelf --replace-needed libpatchelf-prefix-choice.so.1 libpatchelf-prefix-switch.so.1 \
  --force-rpath --set-rpath '$ORIGIN/../lib' app
```

The first stage converts the original RUNPATH into RPATH and stores the new path. The second stage renames the dependency, including the file associated with the imported `PREFIX_1.0` version. Ordinary file success follows from an admitted constructor, a plain input filename, a literal path, an absent debug environment variable, and the actual original file read. The file theorem gives the result of the ordinary write, including write failure. The fresh file and process observations below use the successfully published output. [First-stage admission](../../../../../editor/proofs/PathConstruction.lean) · [Replacement construction and retained readings](../../../../../editor/proofs/WheelStage.lean)

| Linked RUNPATH | Predicted first write sizes | Replacement writes | Final file SHA-256 |
| --- | --- | ---: | --- |
| `$ORIGIN/../old` | 8 and 15 | 10 | ebc099468eb11048d8e248a321f142706ecea04babf1afd39e9abc8562a672e6 |
| `$ORIGIN/../old:$ORIGIN/../unused-prefix-for-relocation` | 8 and 55 | 10 | 084153221745fb51b95d0ad29469fcca6c8ee931aff5fefab5907df217d9ec47 |

Both predicted first-stage files matched an independent forced-path invocation. Running that intermediate failed with status 127 since it searches the new directory for the original basename. The registered combined command published respectively 266164 and 266268 bytes. Reopening each file through both the named and runtime version tables identified the replacement with `PREFIX_1.0`. The executable's old provider gave `42 31`. After moving the edited installation, its new provider gave `42 79`. Withdrawing the new provider produced status 127 and the replacement basename in the loader diagnostic. [Native calls and moved package](replay.py) · [Mapped and section-linked version readers](../rename-package/compare.py) · [Exact input, intermediate, final and interface hashes](receipt.jsonl)

The older selected native `291f10ad…` and its `nameAssignment` both report `invalid version record count` on each original. The first forced-path source condition fails while interpreting the version references. Extra RUNPATH capacity cannot affect this earlier check. LLD keeps auxiliaries later in their ELF version section, beyond the following top-level header. The occurrence reader follows each reference in the section, and on these inputs the subsequent resident two-write resource applies. The second stage still needs placement for the new name. The proof's constructor and its file theorem are unchanged. Even its immediate interface hash was identical across the two builds, while the transitive version-reader interfaces and the commands' outcomes differed. [Earlier reader and acquired source facts](../../../../../editor/Editor/Versions.lean) · [Occurrence interpretation](../occurrences/occurrences.patch) · [Both runs](receipt.jsonl)

Use `python3 -B replay.py /path/to/selected/editor /path/to/occurrence/editor` with the pinned Lean SDK on PATH and both proof projects built. Each run recreates the actual private providers and executable in a temporary directory and checks the same argv against the native and proof input. The replay uses the LLD package and version-rename fixtures in the adjacent research directories. [Linker and provider setup](../package/moved.py)
