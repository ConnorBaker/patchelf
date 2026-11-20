# Indexed path cleanup versus global Nix reference disappearance

This finite comparison uses the installed Nix CLI selected by the parent request packet and one existing independently callable ELF fixture. It performs twelve actual ordinary `--set-rpath --output` commands, eight real Nix dummy-store invocations and four direct `dlsym` object reads, plus the actual Nix NAR reference scanner. It builds no production executable, scanner, client or new DSO. No store registration or permanent store write is involved.

| Original / request | Current Lean raw hash count | Upstream raw hash count | Independent observation |
| --- | ---: | ---: | --- |
| installed CLI / fitting and growing | 1 → 1 | 1 → 0 | requested path/provider; exact dummy-store JSON |
| same CLI + inert trailer / fitting and growing | 2 → 2 | 2 → 1 | all 83 trailer bytes retained |
| ordinary DSO + independent 32-byte object / fitting and growing | 2 → 1 | 2 → 1 | all 32 object bytes retained by actual `dlsym` read |

Scanner membership follows zero versus nonzero count, not the number of occurrences. The independent trailer contains the removed provider's bare 32-byte hash, without `/nix/store/`; the actual scanner still reports that dependency. The installed input is unchanged apart from this appended trailer. The fitting request is 703 bytes, versus the original 757; the growing request is 758 bytes. Both requests omit the old provider directory. All eight resulting CLI files initialize the real provider through `$ORIGIN/providers` and return `{"trusted":true,"url":"dummy://"}`.

Neither editor drops the trailer. For fitting, upstream leaves it at EOF; for growing, upstream keeps it at its original offset 8,288,104 and appends 235,310 bytes afterward. Lean moves the intact trailer to EOF for both requests. Thus retained trailer *content*, retained old offset, and an EOF-relative observation are three different contracts. The first quick private summary incorrectly said both outputs kept the trailer at EOF; these exact coordinates supersede that statement.

The data case reuses the existing Nix `independent.so` fixture's separate `.rodata` hash. The runner changes its existing exported `stub` entry to an ordinary defined 32-byte `STT_OBJECT`, with correct `.rodata` section index, address and size. Its reserved symbol zero, tables and mapping remain unchanged. The object is physically separate from the original RUNPATH. Original and edited files actually load; `dlsym("stub")` reads the same 32 bytes. This is a controlled ELF fixture, not an installed Nix binary or a claim that all its ABI behavior has been established. Both editors remove the old path's occurrence while retaining the independent data reference.

A useful package contract can designate original path occurrences for cleanup while separately retaining this object's value. It cannot also promise disappearance of the dependency from Nix's **global** reference set when the retained object contains the same complete hash. A trailer is not intrinsically disposable: this command's existing conservative policy retains it, and an application can observe it. Relaxing that policy needs a separate permission. Restricting the request to indexed original occurrences also does not prove that every copy of an obsolete path introduced by a relocation is removed; copied occurrences require their own correspondence. The current Lean CLI's surviving old path hash on the unmodified installed input remains an independently observed cleanup limitation.

## Replay

Supply compatible already-built tools and an installed source matching the parent `requests.json.gz`. `REPO` is this checkout. The scanner build instructions are in `runtime-path-stop/nix-path-cleanup/scanner`; `READ` is an existing native build of read.c (`cc read.c -ldl -o read` if needed on a replay host).

```sh
gzip -dc independent-parent.so.gz > "$TEMP/independent-parent.so"
python3 replay.py "$REPO" "$LEAN_EDITOR" "$UPSTREAM_EDITOR" "$NIX_SCANNER" \
  "$TEMP/independent-parent.so" "$READ" "$FRESH_OUTPUT"
```

The output directory must not exist. The runner pins the installed source to the parent packet's SHA before use, constructs fresh provider symlinks locally, checks actual requested prints, records editor/scanner/object-client commands and hashes (the installed client invocation is the pinned parent client.py), and preserves outputs. No absolute temporary path is a required input. Host-installed Nix store paths are obtained from the parent source/request fixture authority, not synthesized. The source family's original SHA is `099b6b11…`; the data parent and elected object sources are `994d083e…` and `7cfa26be…` respectively.

The compared editor is root-supplied frozen `1bce22c4…`; its original binding ledger labels source `8d12764b`. Upstream is the supplied pinned 0.19.3 binary `48efde6a…`. The actual scanner is `059d1ed3…`. These are exact executable observations, not an independent cold build or proof that the current whole production tree refines either editor. Source-only proof development and the initial-object qualifiers elsewhere do not follow from these native tests. All native and scanner status checks are recorded separately from raw hash counts.

The complete clean replay matched all twelve target SHA256 digests from the first run, including scanner memberships, eight successful native provider/JSON observations and four successful object reads. The package ships the compressed reused parent DSO, not a new fixture backend. It adds no Lean or production code; its Python runner and reused C client are charged in cost.json. Compiler/source graph provenance for the supplied editor is the root-supplied ledger, copied without claiming another independent build.
