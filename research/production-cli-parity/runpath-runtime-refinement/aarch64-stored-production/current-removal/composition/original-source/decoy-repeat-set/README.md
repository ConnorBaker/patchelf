# Repeating a normal AArch64 RUNPATH request

The 9796eb3d ordinary command succeeds twice with the same request on the 1,541-byte decoy. Its second publication changes the runtime path from `GLIBCXX_3.4.32` to `LIBCXX_3.4.32`. In a directory containing a marked but callable libapt-private under the requested spelling, the first output runs APT 9.7.6 and the second runs the system APT 2.8.4. The dynamic section’s numerically linked pool and the program-declared runtime pool give the same changed spelling. GNU readelf prints the requested spelling on the second output. The editor’s own path printer rejects the section-name/link inconsistency on both. [Whole results](9796-repeat.json)

| Original | Original → first → second under host AArch64 glibc | Byte comparison |
|---|---|---|
| 1,540-byte named decoy | 2.8.4 → 9.7.6 → 9.7.6 | Both outputs identical |
| 1,541-byte named decoy | 2.8.4 → 9.7.6 → 2.8.4 | Second differs |
| Renamed baseline | 2.8.4, first set refuses | Destination sentinel retained |
| Unmodified package /usr/bin/apt | 2.8.4 → 9.7.6 → 9.7.6 | Both outputs identical |

The matrix also exercises the exact 5dfb78bf ordinary editor on 52 frozen sources, running both set and remove independently on each source. These include the two original decoys, their respective published bytes, the end of each DYNAMIC declaration just before, at and after its first complete DT_NULL, rows at separate origins, duplicate declarations, numeric links, first-NUL boundaries, and changed symbol-name ordinals. The 52 inputs yielded 35 set publications and 36 remove publications. Every refusal preserved the preexisting destination. In the 1,540-byte output both DYNAMIC declarations start at 64,480, the first DT_NULL occupies bytes 64,992–65,007, and the section/program sizes are 528/592. The linked pool has size 1,703 while DT_STRSZ is 1,555. The 1,541-byte first output uses 592/592 and 1,703/1,703. [Exact operations, mutations, native reads and emitted hashes](5df-command-52.json.gz) · [Independent pure operations on the same sources](5df-pure-52.json.gz)

Run from this directory with a fresh absolute work directory, exact pinned AArch64 APT and its companion provider, 5df and 9796 command binaries, and Lean drivers for their respective frozen production objects. Each Lean driver is the matching Lean 4.29.1 binary with its production library search path. These scripts build no product or proof object. The two CLI hashes are recorded in the normal-operation receipts.

```sh
mkdir "$WORK"
python3 fixtures.py --apt /usr/bin/apt --cli "$CLI9796" --out "$WORK/fixtures"
python3 Repeat.py --decoys "$WORK/fixtures" --baseline "$WORK/fixtures/baseline" \
  --apt /usr/bin/apt --provider "$PROVIDER" --out "$WORK/repeat" --cli "$CLI9796" --lean "$LEAN9796"
cmp 9796-repeat.json "$WORK/repeat/repeat.json"
python3 controls.py --decoys "$WORK/fixtures" --out "$WORK/cases" --cli "$CLI5DF" --lean "$LEAN5DF" --provider "$PROVIDER"
gzip -dc 5df-command-52.json.gz | cmp - "$WORK/cases/result.json"
python3 pure.py --lean "$LEAN5DF" --cases "$WORK/cases" --decoys "$WORK/fixtures" --provider "$PROVIDER" --out "$WORK/old-pure"
gzip -dc 5df-pure-52.json.gz | cmp - "$WORK/old-pure/pure.json"
```

The generator validates its source SHA and the two separately published output hashes. APT, its provider and the host loader must match for the native runs. The provider changes only the version literal. APT `--version` and glibc’s chosen library path establish the native observation. The finite matrix and repeated commands establish concrete behavior. The existing source-to-pure-set theorem and repeated-removal theorem address separate operations.

## Reading both declared extents

Two successive pure reader candidates were run on the same sources and every byte array actually published by the 5df commands. The first retains the prior exact DYNAMIC match when available and checks a common same-origin DYNAMIC prefix otherwise. It reaches the string-pool check on the 1,540-byte publication and rejects the 1,555/1,703 mismatch. The second also uses the common span of the independently elected numeric string pools. It returns the seven original references including RUNPATH, and the complete 55-element dynamic symbol-name array. The direct section-linked and runtime reference arrays agree exactly with the registered array on both originals and both first and second publications. The second 1,541-byte publication is successfully read with the wrong runtime spelling. [Reader and import pins](readers.json) · [DYNAMIC-only reads](common-dynamic-52.json.gz) · [Common-pool reads](common-pools-52.json.gz)

| Successful registered observations | 5df reader | Common DYNAMIC extent | Common DYNAMIC and string extents |
|---|---:|---:|---:|
| 52 original matrix sources | 6 | 12 | 28 |
| 35 normal set publications | 1 | 3 | 22 |
| 36 normal remove publications | 5 | 11 | 25 |

Cutting either string extent from 1,555 to 1,554 omits the requested path's first NUL and makes that role’s reference read fail. Both raw extents contain the first DYNAMIC terminator on the genuine published file. Moving either end one whole record before that terminator prevents the corresponding role from completing its bounded scan, even while native glibc still boots. Same-address duplicate section controls distinguish the older exact match, a corrupted exact match’s own link, and two equally loose candidates with no unique election. Changing the first local symbol name to index 1,600 makes the shorter runtime pool fail. Index 1,554 is a nonzero reference to an empty byte string. It remains distinct from the original unnamed item in the registered symbol vector.

On these 52 sources the old and second-candidate pure setters succeeded on 6 and 8 respectively, and pure removals on 5 and 27. Every shared success produced byte-identical output. Pure removal of the actual 1,540-byte fallback now succeeds. Glibc changes from the marked 9.7.6 provider to 2.8.4 and the registered read loses only the path. Both pure setters refuse to repeat the 1,541-byte first output. The ordinary fallback gives the contrary successful result documented above. [Pure source evaluations, emitted registered reads and provider observations](common-pools-pure-52.json.gz)

The version-need distinction is directly observable on the same files. Using the original production requirement decoder on the first numeric GNU VERNEED record and its linked and runtime pools, all four auxiliaries decode on both originals and on the 1,541-byte first output. The 1,540-byte first and repeated outputs and the 1,541-byte second output retain all four auxiliaries via the section and fail on a runtime auxiliary string reference. [Actual equality and version results](common-pools-agreement.tsv) · [Exact calls](Agreement.lean)

To replay with the two source-bound Lean drivers and the normal results from the commands above, run the following from this directory.

```sh
python3 compare-read.py --lean "$LEAN_DYNAMIC" --cases "$WORK/cases" --decoys "$WORK/fixtures" --out "$WORK/dynamic.json"
gzip -dc common-dynamic-52.json.gz | cmp - "$WORK/dynamic.json"
python3 compare-read.py --lean "$LEAN_POOLS" --cases "$WORK/cases" --decoys "$WORK/fixtures" --out "$WORK/pools.json"
gzip -dc common-pools-52.json.gz | cmp - "$WORK/pools.json"
python3 pure.py --lean "$LEAN_POOLS" --cases "$WORK/cases" --decoys "$WORK/fixtures" --provider "$PROVIDER" --out "$WORK/new-pure"
gzip -dc common-pools-pure-52.json.gz | cmp - "$WORK/new-pure/pure.json"
"$LEAN_POOLS" --run "$PWD/Agreement.lean" "$WORK/repeat"/{1540,1541}/{original,first,second} | sed "s|$WORK/repeat/||" > "$WORK/agreement.tsv"
cmp common-pools-agreement.tsv "$WORK/agreement.tsv"
```

The 9796eb3d predecessor proof-stage objects independently reproduced every 5df source and result observation on these 123 byte arrays. The 52 full pure setter and remover evaluations also agreed exactly, including refusal messages, successful bytes, reopened names and references, and native provider observations. [Comparison and actual object hashes](9796-predecessor.json)

```sh
python3 compare-read.py --lean "$LEAN9796" --cases "$WORK/cases" --decoys "$WORK/fixtures" --out "$WORK/9796-reads.json"
python3 pure.py --lean "$LEAN9796" --cases "$WORK/cases" --decoys "$WORK/fixtures" --out "$WORK/9796-pure" --provider "$PROVIDER"
python3 predecessor.py --observations "$WORK/9796-reads.json" --pure "$WORK/9796-pure/pure.json" --objects "$OBJECTS9796" --out "$WORK/predecessor.json"
cmp 9796-predecessor.json "$WORK/predecessor.json"
```
