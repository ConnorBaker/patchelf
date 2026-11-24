# File publication on a successful CLEAR request

At upstream 2b4b49d36, a nonempty `--clear-symbol-version` request that completes its section and row reads marks the file changed. This happens *after the loop*, including when no symbol matches or when both tables contain zero entries. Only matched ordinals receive 1. Successful publication and an altered version word are therefore separate observables. This corrects the initial interpretation that publication depends on finding a symbol. [Actual upstream loop](https://github.com/NixOS/patchelf/blob/2b4b49d36/src/patchelf.cc#L2809-L2835) · [Upstream file write](https://github.com/NixOS/patchelf/blob/2b4b49d36/src/patchelf.cc#L3038-L3046)

The selected 98216382a tests this condition in the ordinary publication decision, after the entire edit has succeeded. The same pass through the version table supplies the resulting bytes. There is no additional tuple, name search or version-table scan. One existing expression changes and the complete production source retains its 3,335 lines. The public file proof is a separate measurement. The preceding debug experiment demonstrated the observable on a repeated successful match; the nonmatching and zero-ordinal controls identify its actual cause. [Selected expression](product.patch) · [Version interpretation](../../../../editor/Editor/SymbolVersion.lean) · [Prior debug experiment](../../layout-options/debug/README.md)

| Successful public action | Effect on original file under upstream and 98216382a |
|---|---|
| No CLEAR, including existing OS ABI or current path SET on these inputs | Identical bytes and original mtime |
| First CLEAR of versioned libc import | New halfword and a working GNU process |
| Already-cleared import, missing symbol, or repeated names with a hit | Identical bytes, updated mtime, preserved ordinary permission bits |
| Miss with named DYNSYM and VERSYM arrays of length zero | Identical bytes and updated mtime |
| Explicit output on an equal-byte miss | Writes destination, preserves original bytes and original mtime |

A genuine GNU unversioned DSO and three neighbors that independently hide the name of .dynstr, .dynsym or .gnu.version all fail after printing the requested OS ABI. The original and an existing explicit destination retain their bytes and timestamps on refusal as exercised. On a two-input call, the first valid equal-byte CLEAR has already updated its mtime when the second source fails. The pre-change 1c88b14c7 leaves the first file’s mtime untouched. The term added to the write predicate is reached only on success. Malformed directories can still differ in diagnostics and acceptance outside these sources. [Replay](replay.py) · [Normal linked-library regression](../../../../editor/tests/package_options.py)

The replay uses a GNU/Linux ELF64 little-endian C compiler and checks bytes, file permissions, mtime, exit statuses and stdout. It needs the original C++ 2b4b49d36 (`48efde6a…`), compact 1c88b14c7 (`8570432d…`) and compact 98216382a (`cfebf972…`). Invoke `python3 -B replay.py PINNED_CPP OLD_COMPACT NEW_COMPACT`. Each ordinary Lean binary was built with the pinned 4.36.0-rc2 SDK. The old and new outputs were also independently built from the same private checkout with just the publication expression changed.
