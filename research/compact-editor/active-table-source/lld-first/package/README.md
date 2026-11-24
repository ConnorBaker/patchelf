# First RUNPATH on a relocated LLD package

A first RUNPATH edit earns a package result when the installed executable finds and uses its provider in the new prefix. The original upstream version-definition fixture exports a function returning 42. The package variant also calls a private shared library. Two implementations return 31 and 79. An executable linked against the versioned provider requests `package_flavor@PREFIX_1.0`. A separate link uses the same function and SONAME without a version requirement. Each has an absent-path and an existing-path build. Before the edit all four run with the original provider supplied explicitly. Only the existing-path pair can also run with the provider environment cleared. [Build, read and execution controls](moved.py) · [Official fixture and Automake outcomes](../../version-package/README.md)

| Private provider import | Source RUNPATH | Selected Lean SET | Upstream SET |
| --- | --- | --- | --- |
| Unversioned | absent | refuses startup DYNAMIC mapping | success |
| Unversioned | existing | success | success |
| `PREFIX_1.0` | absent | refuses version count | success |
| `PREFIX_1.0` | existing | refuses version count | success |

Each SET requests the literal `$ORIGIN/../lib`. The earlier provider remains in the old subdirectory throughout. The edited executable prints `42 79` before and after moving its entire installation. A loader trace identifies the actual relocated library file. Withdrawing that library yields loader exit 127. A same-SONAME provider offering only `PREFIX_2.0` yields exit 1 on a versioned import and prints `42 91` on an unversioned one. The test reopens the named and tagged version-definition addresses and runs the original-address debugger/initializer observer. SET with original-path printing yields the same file bytes or the same refusal and retains the destination sentinel on failure. These twelve package edit requests and the copies of the upstream fixture are independent of the published upstream suite totals. [Pinned binaries and complete per-command readings](receipt.json) · [Running startup observer](../../lld-startup/live.c)

The versioned original has two 16-byte Verneed headers at section offsets 0 and 16. Their Vernaux lists occupy offsets 32, 48 and 64 in an 80-byte section. The old reader bounds the first auxiliary group at the second header. The unversioned private library leaves only the libc requirement. Thus linking with a real version requirement exposes an earlier refusal, even when a RUNPATH already exists and the editor has no need to insert a new row. [Version reader](../../../../../editor/Editor/Versions.lean) · [Wire and native evidence](receipt.json)

The installed-library control gives verified private copies of Ubuntu zlib 1.3 and Nix zlib 1.3.2 a common private SONAME using the selected editor. An LLD executable imports `uncompress2@ZLIB_1.2.9`, decompresses a fixed byte string, and reports both the result and zlib's version. The existing old path selects 1.3. The upstream-edited path selects 1.3.2 after relocation and decompresses `relocated package\n`. Removing the Nix copy makes the loader exit 127. Both original executables run with the Nix provider explicitly supplied. The selected Lean path edits refuse them at version decoding. The consumer is compiled for this comparison and the DSO payloads come from the two named installed distributions. [Installed-library trial](installed_zlib.py) · [Binary hashes and observed effects](receipt.json)

Run `python3 -B moved.py` on the recorded GNU/Linux AArch64 host with the pinned LLD and the two installed zlib files. Supply `--candidate /path/to/patchelf` for an additional editor. The harness compiles pinned upstream from Git and checks the selected native digest before use. It links each executable using a constant output filename because LLD includes that spelling in the version-definition base. Two independent temporary builds produced identical selected/upstream evidence after that correction.

## Separating the two repairs

The exact upstream control is compiled with the script's relative source, version-script and output path. Its original SHA-256 `a066a8b4…` matches the independent Automake receipt. The earlier geometry trial named its executable `vexe` and had a different version-definition base. The package matrix has separate stable inputs. [Automake source fingerprint](../../version-package/receipt.json) · [Earlier geometry input](../../lld-startup/receipt.json)

The initial ordinary layout candidate (`62f6b24b…`) newly performs the first SET on the unversioned-import private package and the exact upstream fixture. It preserves the fixture's initializer reading and reports a new debugger slot. Its evidence is tied to that specific draft binary. The release remains unchanged and the recorded package outcomes make no claim about a later revision of that writer. The version-only candidate (`89dc803f…`) newly performs the existing-path SET on the versioned private library and the installed-zlib package. On their first-path cases it reaches the later `no suitable startup DYNAMIC mapping` refusal. The previously successful unversioned existing-path edit has the same complete bytes with both candidates. To compare an additional native, pass `--candidate FILE --candidate-only`. Each comparison also independently runs both reference editors. [Initial layout evidence](initial-layout.json) · [Version-only evidence](version-only.json)

## Reproducing the earlier editors

The comparisons named `selected` or `lean` in the historical receipts use native SHA-256 `291f10ad59bb264f1547c0df057ac55dfcd760dfb35943791dd58d06286b24fa`. The LLD replay looks for that digest at `editor/.lake/build/bin/patchelf-dcf73c108` and then at the ordinary executable path used by older checkouts. On the measured AArch64 host, use Lean 4.36.0-rc2 on PATH and the following commands from the repository root to restore missing comparison binaries. The baseline build verifies its native SHA-256 before installing. The versioned package replay pins the six-line alternative to `0387d0b5…`. [Resolver](../../lld-startup/historical.py) · [Frozen sources and builder](../build-version-reader)

```sh
area=research/compact-editor/active-table-source/lld-first
mkdir -p editor/.lake/build/bin
"$area/build-version-reader" --baseline editor/.lake/build/bin/patchelf-dcf73c108
"$area/build-version-reader" editor/.lake/build/bin/patchelf-versioned
```

The ordinary selected editor now uses the occurrence reader at digest `d160ac2f…`. Its source-package replay takes the editor directory itself so that the public CLI and its proof imports come from the same build. With the ordinary editor and its proof package built, run `python3 -B "$area/source-package/replay.py" editor` from the repository root. [Source constructor and package](../source-package/README.md)

With the occurrence native installed as the ordinary executable, the moved-package, rename-package, shared version-count, and root-suffix replays reproduced their saved results. The compiled linked reader reproduced its upstream and earlier Lean rows. The current source-package constructor reproduced its occurrence-native row, including the proof-interface digests. The supplementary replay reproduced all 45 Automake verdict files, all three LLD file-and-process records, the original patch digest and the resulting source blob. Its full raw logs and generated fixture manifest had different digests. [Version chains](../version-count/chains.json) · [Earlier root-suffix law](../root-suffix/receipt.json) · [Supplementary replay](../occurrence-suite-extra/README.md)
