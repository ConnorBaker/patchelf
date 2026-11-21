# Elected version-role meaning in MIPS path growth

The ordinary MIPS path-growth branch now compares the ordered, path-filtered strings of each dynamic role together with its GNU requirements, definitions, symbol exports and version bindings. It uses the same role projection as the i386 dependency editor. This removes construction of a synthetic dependency-edit source with empty linked strings, objects and object data. The old projection also mapped an empty substitution over every retained string and copied each role to filter its strings.

Product 35e6ec0003d379f3443e5a2aae55c608d6a07ec0 has parent 7e6a0ef5dc169d860f2d8fe45f82e48f0ebacd42. The normal Main source cone contains 105 project modules and two upstream Cli modules. Project source increases from 29,837 to 29,838 physical lines with 26,769 nonblank in both. Cli contributes another 1,778 physical / 1,604 nonblank in both. The patch changes two production files, adding ten lines and removing nine. The reason to select it is the direct expression of the two callers' observations. No speed measurement was made.

[Comparison.lean](Comparison.lean) proves i386 Source.meaning unchanged by definitional equality for arbitrary roles and substitutions. For MIPS, oldVersions is a pure padding map over the new reader for every file, including errors. The Boolean before/after comparisons coincide without a LawfulBEq assumption on the decoded payload. The set_eq theorem establishes the complete Except result of setClassPath for every input, request, mode, interpreter, page size and keepOld setting. It includes other failing operations between the two reads. [Baseline.lean](Baseline.lean) separately checks the historical definitions against the unchanged parent. The 143-line comparison and 71-line baseline contain the old definitions and are external to the executable's 105 project modules. Their maintained comparison cost is 214 physical lines in addition to the net production line. The internal MIPS reader's result type has deliberately changed. Its only in-tree user compares two results in setClassPath. Source.meaning and setClassPath keep their original public types.

The new native executable was built from a clean Git export with Lean 4.29.1 and Cli 7802da01, 220 Lake jobs. The [binding ledger](bindings.json.gz) records 107 source and primary artifact hashes and 2,022 compiler import artifact rows. [Native results](native.json) compare nine ordinary commands against the exact 7e6a executable. Default and forced MIPS growth and four provider/auxiliary alias cases emit byte-identical files. An occupied-gap refusal preserves the sentinel and the exact error. Both i386 cases use an actual nonidentity replacement. The product's broad suite remains the separate run on the parent revision.

[Reader controls](readers.log) distinguish changing only the path, changing a retained provider spelling, and truncating the header. The i386 operative and zero-role-value fixtures each elect two roles and a nonidentity renaming changes their meanings. The compiled proof quantifies over arbitrary inputs independently of these witnesses. The observations cover the already selected readers. They add no claim about every loader or arbitrary ELF feature.

Build each revision with its pinned Lake project, then run the following from this directory.

```sh
python3 compare.py --repo "$REPO" --baseline "$OLD_BIN" --candidate "$NEW_BIN" --result "$REPORT"
LEAN_PATH="$NEW_LIB:$NEW_CLI_LIB" lean -DwarningAsError=true -o "$PROOF/Comparison.olean" Comparison.lean
LEAN_PATH="$PROOF:$NEW_LIB:$NEW_CLI_LIB" leanchecker Comparison
LEAN_PATH="$OLD_LIB:$OLD_CLI_LIB" lean -DwarningAsError=true Baseline.lean
```

Set PROOF to an empty directory. NEW_LIB and OLD_LIB are their respective production Lake build/lib/lean directories, and the CLI_LIB variables are the pinned external Cli build/lib/lean directories. compare.py reads the original inputs and archived independent alias generator from Git. Both native SHA-256 digests appear in native.json.
