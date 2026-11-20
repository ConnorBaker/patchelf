# Cached NEEDED substitution through the actual command

The staged certifier computes output bytes and proves their publication by the normal --replace-needed command after it has qualified **two different input states**. It checks the original cache metadata and request, runs cache removal, reparses its real output, and qualifies stored-name substitution on that intermediate file. The final replacement bytes are produced from the qualified sparse assignments. Their parse, validation, GNU version observations, and reached command output are proved by the same definitions used in the cache-absent theorem. [Staged constructor](CachedWitness.lean) · [Composition](CheckedCache.lean)

The first request retains the ordered dynamic names and the GNU provider/auxiliary observations it asks for. Cache removal can change section numbering and program headers. The intermediate check compares its decoded names and auxiliary requirements to the originals. Equal observations and runtime presence imply equal elected production requests on the two files. That equation lets the original flag runner apply its original request to the reparsed file. On a successful reached read the public command writes the certified output under the normal logging, chmod and error policy.

**Applicability boundary.** Original cache resources imply the cache-removing writer produces bytes. The staged certifier then checks intermediate parsing, source name equality and fresh substitution resources. A theorem deriving those intermediate conditions solely from original-file reindexing and protected source spans remains open. Two native-derived aliases explain the remaining work. A cache-note extent redirected to ELF identification leaves a valid projected record but clobbers the real magic. A note extent redirected to an active provider string allows the intermediate file to parse yet changes an elected name. Both edits are rejected and preserve the pre-existing destination. The stored-name realization and final validator theorems remain independent of any final-output checks. [Cache remover, source model and discriminators](../cached-needed-dispatch/README.md)

On a native two-provider AArch64 executable, the compiler placed .interp at 0x1000, the production command built a real resolution cache, and GNU strip removed debug information. The cached source contains a complete body with zero nonempty unowned holes and no retained program read crossing the selected pool. The original request actually invalidates its cache. Qualifying both stages and the normal CLI produced identical bytes, SHA-256 7bae868aff6756e5a12e57cd92e6a59f1cbdf3ff239ef596936ffcb7a378a98a. The source ran with the original providers and the edited file ran with the renamed provider. That is one observed provider world. The theorem specifies the elected ELF readers and the output action. [Replay](replay.py) · [Results](native.json)

The cached endpoint has 1,702 research lines across 21 modules. The two new caller/qualifier modules contribute 164 lines. The complete maintained Lean source cone on production f639798 is 27,424 physical lines including meta imports and earlier verification modules. These costs and a 13-line witness runner are reported separately. There is no production retirement. The original no-cache catalogue retains its published file-resource proof source via its old Git pin; the cached successor reuses the generalized full-body trailer law. [Source costs](source-cost.json) · [Exact sources](source-pins.json)

## Replay

Use the SDK and production checkout setup from the adjacent cache-absent package, with production f639798. Set PACKAGE to this directory, PRODUCTION to the production checkout, REPO to the Git store containing the pinned research history, and FIXTURE to the native generator output from the adjacent production-needed-controls package.

~~~sh
work=$(mktemp -d)
python3 "$PACKAGE/../production-needed-public/verify.py" \
  --lean "$(command -v lean)" --repository "$REPO" --production "$PRODUCTION" \
  --revision f639798 --catalogue "$PACKAGE/source-pins.json" --output "$work/proofs"
python3 "$PACKAGE/replay.py" --lean "$(command -v lean)" --production "$PRODUCTION" \
  --imports "$work/proofs/imports" --fixture "$FIXTURE" --output "$work/controls"
~~~

The first source-reverse attempt used a development module that indirectly imported the no-cache state normalization. The frozen cache module exposes its own state and has a narrower import set. Rebuilding on the final published graph caught the absent explicit import. The current source names that dependency directly.

Final source-reverse verification on f639798 built 21 fresh research modules and audited 816 owned declarations, all using only standard Lean axioms. [Verification receipt](verification.json)
