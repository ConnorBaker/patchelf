# Portable historical Lean release-content ledger

This sibling preserves project-authored historical release assessments that were previously only in the local research ledger. It complements the committed [current release/branch/WP comparison](../release-branch-wp-20261119/README.md); it does not replace that comparison or turn the old assessments into verified ELF API adequacy.

The losslessly compressed [content ledger](content-ledger.json.gz) contains 138 official tag URLs and commit/body hashes, 137 historical review statuses, 44 tag-specific design assessments and additional historical reviewer findings on 31 tags. Capture identities distinguish GitHub announcement bodies from normalized official-manual captures. The per-tag records preserve patch/RC distinctions and which release a family manual URL actually represented at capture. For example the historical 4.36 family page was explicitly bound to rc2. v4.36.0's later announcement-body change remains separate from that historical capture.

## The 138th release and the counted-path check

The last entry is **v4.37.0-rc1**, published 2026-11-18 at 13:48:41 UTC on commit `0b77e12952ad39077d80d8bd6b66d601f225c321`. Its GitHub body identifies RC1 and links to the manual. The exact API body (UTF-8, no added newline) hashes to `0ac3e87303f864d097051e3e45d143d5e96b82f5fff352a8becefa232cfdec86`. The manual URL ends in `v4.37.0/`, but its November 19 source explicitly titles and dates the page RC1 and warns that the notes may change. Its 103,555 source bytes hash to `5ef4efbaaa18433b93afa1cc7626d9bdb5e04b94c1f143f9f2de4a97fa904f1f`. The frozen historical ledger still has 137 historical reviews. The [subsequent content audit](../release-content-20261119/README.md) already processed the complete RC1 page and tested selected applications. [Official announcement](https://github.com/leanprover/lean4/releases/tag/v4.37.0-rc1) · [Pinned RC1 manual](https://github.com/leanprover/reference-manual/blob/380a5845c265abde0d4de38bba2f99f8a50519e7/Manual/Releases/v4_37_0.lean#L16-L36)

On November 20, all 138 ordinary GitHub releases from 4.0.0 through this RC matched the ledger's tag commits and announcement-body hashes (49 stable, 89 RC). The remaining five published announcements were pre-4.0 milestones. All 46 release-page source hashes matched the companion corpus. The older 44-page capture omitted the 4.20.1 patch page and this RC1 page. Four stable patches have individual announcements but no dedicated manual page at the pinned revision (4.6.1, 4.9.1, 4.24.1, 4.25.2). Stable 4.36 notes were updated after the historical RC2 capture. Separate RC announcements may describe changes absent from a series page. The Lean checkout's `RELEASES.md` points to the official reference; its `doc/` tree documents development and release procedure. [Corpus by tag and manual page](../release-content-20261119/corpus.json) · [Historical comparison](../release-content-20261119/historical.json) · [Lean release policy](https://github.com/leanprover/lean4/blob/0b77e12952ad39077d80d8bd6b66d601f225c321/RELEASES.md)

One previously untested application is RC1's `Bool.dand`. Its second check receives a proof that the first returned true. A strict run on the exact RC1 SDK proved for arbitrary bytes and offset that guarding the production counted-slice test with a bounds check gives the same Boolean as the existing test alone. Equality to the full operand plus a terminator already implies the bound because extraction clips at the end of the pool. The existing 4.29.1 caller proof still supplies the selected pool and offset and relates its counted bytes to the first-NUL lookup. A runtime object's reference count (`owned_ref`) and a WP frame rule have different inputs: neither elects that ELF owner. RC1's frame automation can reuse an established frame theorem. The measured reader/WP comparison and the counted-path proof remain the evidence for those callers. This review supplies no product-build result or general API-adequacy claim. [RC1 dependent Boolean and runtime ownership entries](https://github.com/leanprover/reference-manual/blob/380a5845c265abde0d4de38bba2f99f8a50519e7/Manual/Releases/v4_37_0.lean#L429-L447) · [Frame rule](https://github.com/leanprover/lean4/pull/16093) · [Strict RC1 probe](CountedGate437.lean) · [Actual counted-path reader and counterexamples](../counted-path-projection/README.md)

The source owner independently rehashed the 44 official body and HTML archive member captures and old/current GitHub body hashes. [integrity.json](integrity.json) pins compressed and expanded bytes and coverage counts; the ledger also pins its historical inputs. Full third-party release text, commit subjects and person fields are excluded. The included prose is project-authored assessment, with original official URLs retained; no separate license determination for individual GitHub announcements is asserted. The owner used an explicit field allowlist and checked for private absolute paths and credential patterns. No environment snapshot is included.

From any working directory, verify the package and all companion tag pins:

```sh
python3 /path/to/release-content-ledger-20261119/verify.py
```

To inspect or extract the exact portable JSON:

```sh
gzip -dc content-ledger.json.gz > content-ledger.json
```

This validates packaged provenance and recorded coverage. It does not refetch mutable upstream content, establish all-source API applicability, upgrade the selected compiler or close executable ELF semantics, certified public insertion or upstream patchelf parity. The original large historical archives remain source-hash references rather than repeated package payloads.
