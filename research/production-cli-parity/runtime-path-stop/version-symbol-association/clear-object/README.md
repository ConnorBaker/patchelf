# Clearing a symbol version can alter a different exported object

On each source, the ordinary command requests only `--clear-symbol-version api`. Upstream elects the sections named `.dynstr`, `.dynsym` and `.gnu.version`, looks up each symbol name, and writes the class-encoded global version index 1 for each match. A separate observer reads the two-byte object `second_need` through the dynamic loader. Clearing the selected name and retaining that object impose distinct equations on a shared cell. [Upstream implementation at 2b4b49d](https://github.com/NixOS/patchelf/blob/2b4b49d36b62690860414dd127f567be4f1f3208/src/patchelf.cc#L2809).

| Original object | Native read before → after clearing api, Lean 22b and C++ | Actual Lean object observation equal |
| --- | --- | --- |
| In the selected halfword, named and runtime symbol tables agree | 3 → 1 | No |
| Adjacent unselected halfword | 1 → 1 | Yes |
| In the selected halfword, only the runtime symbol table declares an object | 3 → 1 | No |

The called function returns 35 throughout. Clearing `anchor` or an absent name preserves the unrelated object's initial value on all three sources. The C++ reference and candidate agree on the nine commands, including the two unwanted changes. Operational parity alone would miss both. [Nine ordinary Lean runs](22b56f39.json) · [Nine C++ runs](upstream.json) · [Actual object and symbol readback](readback.json).

Within a fixed placement, the same version byte cannot equal both 3 and 1. A different layout can satisfy the elected object-value observation: after clearing the version, the fixture has the original value 3 in its allocated version-need section. Changing the object's two symbol declarations to identify that value restores the loaded object and its nominal file bytes. The actual `MappedPathSet.initialObjects` agrees between the original and this alternative. Its symbol address changes to 0x31e. A caller retaining the object's address would need another construction. [Constructive alternative](alternate.py).

On AArch64 Linux run `python3 replay.py EDITOR NEW_DIRECTORY`. For the independent reader, supply the checked build's product and Cli imports in `LEAN_PATH`, then run `python3 observe.py NEW_DIRECTORY LEAN_4_29_1`. The generated inputs use the archived fixture and each native data read occurs in a fresh process. [Native replay](replay.py) · [Input derivation](make.py) · [Lean reader](ObjectRead.lean).

Root reran the nine original calls on the joined 8d12764b binary. Both conflicting `api` edits now refuse and preserve the destination. The declared-object case fails at source byte licensing. The runtime-only case fails at the independent initial-object observation. All seven controls with an adjacent object or unselected name succeed, preserving both the function result and object value. The alternative above demonstrates feasibility for the object-value contract even though the current standalone command refuses. [Joined command outcomes](8d12764b.json).
