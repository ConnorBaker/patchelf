# Which other commands change this mapped note?

On both existing inputs from `mapped-note.py`, the ordinary selected command succeeded on the following four edits. A fresh named and runtime cache inspection stayed empty in all eight files. An independent read of the program-note fields recovered the original type, owner and descriptor. [Cross-operation replay](note_operations.py) · [Source pair and independent reader](mapped-note.py)

| Arguments | SONAME after | Search path after | NEEDED and GNU version owner after |
| --- | --- | --- | --- |
| `--set-soname NixOS` | NixOS | NopeX | libdep.so |
| `--replace-needed libdep.so NixOS` | libcombined.so | NopeX | NixOS |
| `--add-rpath NixOS` | libcombined.so | NopeX:NixOS | libdep.so |
| `--force-rpath --add-rpath NixOS` | libcombined.so | NopeX:NixOS | libdep.so |

The original alias on the mapped input belongs to the search-path spelling. Even though the new dependency has the same requested name as the SONAME, these requests select different original storage. At original file offset 70105, the dependency rename changes the first six bytes of `libdep.so\0` to `NixOS\0`. The separate spelling at 833 and the mapped owner at 70396 remain intact. The replay also checks that both original files take the original-unmarked route and that the native rename output equals the first successful `Replacement.edit?` result. This establishes retention for these particular files. The second pair makes the dependency and note readers select the same original spelling. [Replacement selection](../../../../theory/ElfTheory/CachedReplacement.lean) · [In-place and growth priority](../../../../theory/ElfTheory/TableReplacement.lean)

## Make the version owner, dependency and note share the original spelling

The second pair sets both NEEDED and GNU verneed's `vn_file` to the original spelling `NopeX`. Both libraries use real versioned providers from their relative search directory. Only one PT_NOTE observes those spelling bytes. On each original a fresh process calls the provider and returns 65. On every edited file below it calls the requested provider and returns 113, and `readelf -V` reports the requested version owner. The foreign note distinguishes the three editors. Its reader follows the program header and the declared owner length. [Source generator and reader](mapped-note.py) · [Process and public command](note_operations.py)

| Executable SHA-256 prefix | Declared owner after replacing NopeX with NixOS on the shared input | Cache interpretation |
| --- | --- | --- |
| `5c3fbedff682` | Five bytes spelling NixOS followed by NUL | A new runtime cache appears |
| `aed2f3d5309f` | Six bytes spelling NNixOS | Still absent |
| `14d4fbb1f338` | Five bytes spelling NopeX followed by its original NUL | Still absent |

On the control, the note belongs to GNU and keeps its value on all three editors. The selected product interprets ordered note sections and program notes as opaque payloads alongside the Nix cache reading. A program note has a file payload and one optional mapped payload for each modeled page size. The observation includes padding. Section ordinals, physical origins and program virtual addresses can change while these values remain equal. Where either directory cannot be decoded, the carrier result records failure for the whole query. [Consumer and original storage](../../../../editor/Editor/ResolutionView.lean)

The earlier dependency choice still wins if its published file preserves these readings. Otherwise the original carrier areas constrain the existing spelling assignment. The selected file is read again under its own headers. The source theorem derives a successful ordered substitution and subscriber retention when the fixed pool admits a compatible assignment and all bytes the original note query uses are outside its writable set. That sufficient condition rejects the shared input above even though the public editor succeeds there. The positive source certificate uses an independently linked library. Search completeness for all note-preserving assignments remains open. [Source theorem and alternatives](../../../../theory/ElfTheory/CachedReplacement.lean) · [Computing the certificate](../../../../theory/tests/CachedReplacementSource.lean)

Run `python3 -B research/compact-editor/bounded-spelling-roots/mode/note_operations.py` from the repository root with the pinned SDK on PATH. The optional `--theory FILE` selects an archived native. Use `--expect-prior-note` for the first row and `--expect-cache-only` for the second. The generated packages and probes use a temporary directory.

## When can a dependency keep its index inside a descriptor?

Two 70,412-byte GNU libraries give both DT_NEEDED and the GNU version owner index 324. Their pool starts at file offset 70,080. The six bytes at index 324 spell `NopeX` followed by NUL. The PT_NOTE owner is `Other` and its descriptor starts at that same index. On one original the carrier ends after `Nope`. On the other it also contains the `X`, NUL and two padding bytes. Only the descriptor and carrier length fields differ. Both original libraries return 65 through the versioned provider. [Source construction](mapped-note.py) · [Independent readers and runnable replay](descriptor-alias.py)

At the original index, compare the requested spelling **including its NUL** with the retained descriptor wherever their byte ranges intersect. For every cell below the replay also writes just the new spelling at the original index and calls the provider. All eight such calls return the requested value. The original note fields survive exactly the two compatible assignments. On the ordinary command's output, the note fields survive in all eight cases. The process that calls the provider also reads the carrier via its own program headers. [Constructed candidates and public outputs](descriptor-alias.py)

| Request | Original index compatible, 4 / 6 bytes | Published index, 4 / 6 bytes | Versioned call |
| --- | --- | --- | --- |
| `NopeY` | yes / no | 324 / 332 | 75 |
| `NixOS` | no / no | 332 / 332 | 113 |
| `Nop` | no / no | 328 / 332 | 87 |
| `Nope` | yes / no | 324 / 332 | 95 |

Both published index operands were read through the new file’s PT_DYNAMIC. Index 328 fits in the original pool after the shorter carrier. Index 332 equals the original pool bound. These are choices the two executables made on these inputs. The overlap equation alone establishes whether the original descriptor and requested spelling agree at index 324. [Operand and pool readings](descriptor-alias.py)

The two references need the same name and may use different indices. Lean's existing word and spelling inverses compute their common requirements with the original descriptor. On the six-byte fixture, indices 320 and 316 satisfy those three readings inside the original pool. Installing both names by hand confirmed the versioned call returns 87 and the descriptor survives. The foreign note's owner changes and the running process reports different carrier bytes. Requiring the original owner rules out this assignment. This witnesses why failure in a restricted set of indices cannot establish a need to grow the file, and why preserving the descriptor alone can give the wrong result. [Finite-index theorem](DescriptorChoice.lean) · [Running control](descriptor-alias.py)

On those same originals, Lean obtains every NEEDED, runtime version-owner and section-linked version-owner reference from `VersionOwners.route`. The program header and its page-selected backings supply the complete carrier to retain. The original index words all point at the foreign descriptor. The experiment offers every index from that spelling to the end of each reader’s original bounded pool. All selected words, the bounds and the note size come from the file. The Python reader independently follows the dynamic tags, including DT_STRSZ, and checks the operand sites and bounds. [Original-file calculation](DescriptorChoice.lean) · [Reader comparison](descriptor-alias.py)

For the four-byte descriptor, the derived files for both `NopeY` at 324 and `Nop` at 328 equal the ordinary `CachedReplacement.edit?` result over all 70,412 bytes. With six bytes, the original suffix supplies neither assignment. The solver reports absence before emitting a file or rereading its names. Offering two positions inside the foreign owner admits `Nop` under descriptor retention and refuses it under complete carrier retention. Choosing the suffix as available storage and limiting this comparison to co-located nominal and mapped carriers delimit these results. The general inverse theorem quantifies over the offered indices and enrolled bytes. [Exact domain and source check](DescriptorChoice.lean) · [Ordinary editor](../../../../theory/ElfTheory/CachedReplacement.lean)

With the pinned Lean on PATH, from the repository root run `python3 -B research/compact-editor/bounded-spelling-roots/mode/descriptor-alias.py --theory FILE` for each native. Before (`518e369e0239`) and after (`47214ce7866c`), the complete stdout matched byte for byte, including each published file's SHA-256. Its SHA-256 was `4eb2d4d4177125fc70edf2ebb0dea12bb01bfa7f45e19e56e90c99680d0a836c`. [Replay](descriptor-alias.py)

### When does the original four-byte carrier guarantee publication?

On the four-byte original, `OriginalNoteFrame.from_original` proves that the public replacement publishes a file, gives each enrolled role its requested name, preserves the enrolled subscribers, and reproduces the complete original note state. The sole capacity premise is one mutually consistent assignment of index words and bounded spellings licensed while retaining all original note carriers. Dropping those carrier constraints admits the same assignment to the earlier fixed writer. If that writer's file passes the public note check, its role and subscriber laws apply. Otherwise the carrier-retaining writer wins. The proof transports the actual section election across the writes, then uses locality for the remaining named, runtime and opaque-carrier reads. The executable certificate returns a proof of these public properties from the original alone. [Public theorem and certificate](OriginalNoteFrame.lean) · [Underlying finite resource](../../../../theory/ElfTheory/NeededPool.lean) · [Public writer](../../../../theory/ElfTheory/CachedReplacement.lean)

Both the section-name and dynamic-name tables occupy [70080, 70412). Retaining the carriers still leaves eight writable bytes in this 332-byte table. Its whole-table read therefore fails the earlier locality test. The alternative election reader compares 20 bytes for each possible start of `.note.nixos.ldcache` including its NUL. Its windows for `.strtab` and `.shstrtab` include writable offsets 70382 and 70383. The actual original strings including their terminators occupy [70364, 70372) and [70372, 70382). There are 21 section rows. The public lookup skips row zero, and all 20 remaining original spellings through NUL lie outside the writable set. Their unchanged decoded values give the same optional section choice. The four-byte original certifies both `NopeY` and `Nop`. On the six-byte original the same section condition holds, but neither role can place either new spelling at or beyond its old index inside this pool while retaining the carrier. This checker only offers that suffix for changed roles. The earlier public replay obtains both changes at 332. [Source and independent byte reader](descriptor-alias.py) · [Fixed-width election](../LabelElection.lean) · [Bounded string equation](../../../../editor/Editor/StringPool.lean)

The section directory elects the ELF header, the section entries and the bounds of their label pool. Applying `Section.Scope.lookup?` to the pool gives either the first matching entry, absence, or a format error. `selectedViews` consumes that answer and the header. Consequently two files with the same original directory observations and decoded section labels use the same continuation. `Query.locality` applies to that continuation and independently to the opaque carriers. The source qualifier computes what must remain constant on the original file. It still requires every non-null row to have a readable name, including rows after an early match. [Section interpretation](../../../../editor/Editor/ResolutionView.lean) · [Lookup order](../../../../editor/Editor/Section.lean) · [Source proof](OriginalNoteFrame.lean)

The reader before and after this factoring denotes the same `Reading Views` for every file size. Lean reduces both programs to the same monadic expression using `bind_assoc` and `pure_bind`. Equality of the entire query preserves errors and adaptive read spans, including cases outside the source qualifier. The `uncached_retained` equation names which carrier-retaining file the public command publishes when its earlier candidate is rejected. The earlier `frozen` source law still covers files whose entire note-query spans are stable. Its predicate, proof and comments occupy 31 lines and 2,488 bytes. [Query semantics](../../../../editor/Editor/AreaQuery.lean) · [Public selection](../../../../theory/ElfTheory/CachedReplacement.lean)

The comparison below uses revision `62c785538` as its baseline. The general proof loses the evaluator-step, step-count, private-name macro and three-fetch lemmas. Source acquisition of the actual directory replaces four independently reimplemented header and table checks. The marked and unmarked proofs share the effect of `retaining` on both results and spans. The selected executable continues to read the bounded pool and use the original section lookup. [Original and factored proof](OriginalNoteFrame.lean) · [Maintained reader](../../../../editor/Editor/ResolutionView.lean)

| Source at the same guarantees | Before, lines / bytes | After, lines / bytes |
| --- | ---: | ---: |
| Maintained `Editor.ResolutionView` | 133 / 5,986 | 140 / 6,345 |
| Maintained `ElfTheory.CachedReplacement` | 221 / 12,817 | 229 / 13,372 |
| General research theorem, including import and commentary | 193 / 10,838 | 146 / 8,390 |
| Source witnesses and runner | 67 / 3,368 | 64 / 3,172 |
| Four affected units together | 614 / 33,009 | 579 / 31,279 |

Maintaining the two production modules costs 15 additional lines and 914 bytes. The full editor grows from 5,938 lines and 309,638 bytes to 5,953 lines and 310,552 bytes at this comparison, with 5,543 source lines reachable from the command. Including the matched research theorem and witness saves 35 lines and 1,730 bytes overall. The scope is the carrier-retaining fixed-pool source theorem. The six-byte file still distinguishes the source checker's admitted suffix from an ordinary public edit. The descriptor replay on the baseline and factored binaries printed byte-identical stdout, SHA-256 `4eb2d4d4177125fc70edf2ebb0dea12bb01bfa7f45e19e56e90c99680d0a836c`. The paired foreign-owner replay also gave identical output (SHA-256 `bd7907d7342ba53d18821f28c130321ace8612db1cc46270454bcbcfa88d7cfd`). The marked and unmarked public-source replays passed. Lean’s fresh kernel checker accepted both the original-source theorem and the all-input comparison using only `propext`, `Classical.choice` and `Quot.sound`. [Public byte and execution checks](descriptor-alias.py) · [Foreign owner](note_operations.py) · [Original-source replays](../../../../theory/tests/needed_cache.py) · [Whole-editor baseline](../../../current-plan.json)

From the repository root, this original-only replay prints true for each four-byte request and false for each six-byte request.

```sh
python3 -B - <<'PY'
from pathlib import Path
from tempfile import TemporaryDirectory
import runpy, subprocess

mode = Path("research/compact-editor/bounded-spelling-roots/mode").resolve()
sources = runpy.run_path(str(mode / "mapped-note.py"))["sources"]
with TemporaryDirectory() as work:
    files = []
    for size in (4, 6):
        folder = Path(work) / str(size)
        folder.mkdir()
        files.append(sources(folder, dependency_owner=True, descriptor_size=size)["overlap"])
    subprocess.run(["lake", "env", "lean", "--run", mode / "OriginalNoteFrame.lean", *files],
                   cwd="theory", check=True)
PY
```


To check the all-input query equality independently, extract the previous reader body from Git. The temporary module uses the same current section, segment and scan interpreters on each side. This isolates the section decomposition in this comparison. The standard lawful-monad instance for this query is already used by the section election proof. [Earlier election proof](../LabelElection.lean)

```sh
python3 -B - <<'PYPROOF'
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess

reader = "editor/Editor/ResolutionView.lean"
old = subprocess.check_output(["git", "show", "62c785538:" + reader], text=True)
old = old[old.index("def reading (size"):old.index("def inspect (src")]
old = old.replace("def reading (size", "def baselineReading (size", 1)
laws = Path("research/compact-editor/bounded-spelling-roots/LabelElection.lean").read_text()
laws = laws[laws.index("private instance : LawfulMonad"):laws.index("private abbrev eval")]
proof = """theorem exactQuery (size : Nat) : reading size = baselineReading size := by
  simp only [reading,sectionDirectory,selectedViews,baselineReading,bind_assoc,pure_bind]
#print axioms exactQuery
"""
source = Path(reader).read_text().replace("end Editor.ResolutionNote", old + laws + proof + "end Editor.ResolutionNote")
with TemporaryDirectory() as temp:
    path = Path(temp) / "Exact.lean"
    path.write_text(source)
    subprocess.run(["lake", "env", "lean", path], cwd="theory", check=True)
PYPROOF
```
