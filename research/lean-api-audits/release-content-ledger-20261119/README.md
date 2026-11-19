# Portable historical Lean release-content ledger

This sibling preserves project-authored historical release assessments that were previously only in the local research ledger. It complements the committed [current release/branch/WP comparison](../release-branch-wp-20261119/README.md); it does not replace that comparison or turn the old assessments into verified ELF API adequacy.

The losslessly compressed [content ledger](content-ledger.json.gz) contains 138 official tag URLs and commit/body hashes, 137 historical review statuses, 44 tag-specific design assessments and additional historical reviewer findings on 31 tags. Capture identities distinguish GitHub announcement bodies from normalized official-manual captures. The per-tag records preserve patch/RC distinctions and which release a family manual URL actually represented at capture. For example the historical 4.36 family page was explicitly bound to rc2. v4.36.0's later announcement-body change remains separate from that historical capture.

Historical statements that a reviewer read a body are attributed research records, not a new independent reading or endorsement of every old application claim. The current 138th record is a metadata/source-application delta, not an additional historical full-note read. The actual ELF WP replay uses the pinned 4.36rc2 SDK; a record referring to 4.37 APIs does not establish a 4.37 ELF project build. The direct existing proof remains shorter in the compiled comparison.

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
