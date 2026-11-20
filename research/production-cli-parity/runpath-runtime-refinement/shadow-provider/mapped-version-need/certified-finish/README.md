# Source-qualified finalization of a versioned i386 dependency replacement

At production revision `797e1886e7a5f4d254c157b99df0e12155d9fa75`, an edit can set the section-linked dependency correctly while a loader-selected version requirement still names the original library. This packet proves success of the actual production finalizer on an executable family of such inputs. Its arguments are the original ELF, the candidate ELF supplied by the preceding edit, and the simultaneous substitution. The qualifier also takes the expected replacement provider name. It inspects those inputs and the proposed write support. It never decodes the destination as a precondition. [Producer and theorem](source/FinishCertified.lean), [resource qualification](source/FinishSource.lean).

For every admitted input pair, `VersionWord.useful` gives output bytes returned by both `NeededReplacement.finishForeign` and `MappedRequirements.repair`. Each input and output elects its own mapped DYNAMIC tables. For both i386 program roles the output requirements equal simultaneous source filename substitution, including the retained auxiliary records. The symbol observations retain the ordered version-index halfwords and their associated symbol data and names. `certifyFinish` returns those bytes with the proof. [Exact observation](source/CheckedMeaning.lean), [complete implicit operands](../provider-operands), [symbol observations](../versym-source-frame).

The realization here is a single compatible provider-word write on a singleton GNU requirement group. Source checks cover mapped rows, selected sections, string-pool bytes, matching symbol ownership, and the PLT relocation operands the finalizer retains. A whole-pool clearance check excludes some harmless overlaps. An overlapping observed symbol string and a mismatched incoming relocation operand are separate refusals. Declared requirement count zero still reaches the first group on the tested loader. The raw count and traversed groups are separate evidence. [Source controls](comparison/shared-source-results.json), [word equation](../repair-source-equation), [program-role re-election](../../../../runtime-relocation-origin/implicit/provider-string-roles).

The two native inputs request `libchoice.so → other.so`. The fitted incoming edit already updates the two dependency occurrences. The certified finalizer additionally changes the mapped requirement word at file offset 21924. On count one and zero the final outputs match the normal CLI byte for byte. The executable exits 35 with the original provider and 88 with the selected replacement in the recorded i386 provider world. Trying the earlier stored candidate instead preserves the sentinel and refuses because its incoming dependency strings disagree. [Applied branch and native executions](../branch-controls), [replay](replay.py).

The general theorem starts at the real finalizer call. The driver obtains its fitted candidate by actually calling the upstream stage. Success of that first edit, command dispatch, and output publication from the original file have finite controls here. Their general source qualification remains open. Provider selection also depends on exports and the runtime search environment.

## Cost and replay

| Root | Production modules / physical lines | Research modules / physical lines | Total physical / nonblank |
| --- | ---: | ---: | ---: |
| Actual production command | 81 / 24249 | 0 / 0 | 24249 / 21703 |
| NeededReplacement | 45 / 18118 | 0 / 0 | 18118 / 16262 |
| FinishCertified | 46 / 18168 | 33 / 1938 | 20106 / 18082 |
| CertifiedMain | 46 / 18168 | 34 / 1951 | 20119 / 18095 |

Sharing the candidate's mapped-role observation between eligibility and soundness drops one research module and 17 physical lines from the matched FinishSource cone (19804 to 19787). With identical final theorem and command sources the measured CLI cone also falls from 20136 to 20119 physical lines (18111 to 18095 nonblank). The source comparison holds the final observer fixed. Both lower variants preserve the two outputs and five tested refusals. The proof-carrying caller still costs 1951 research lines including imported proofs. This packet changes no production code. [Measured dependency inventory](cost.json), [original caller inventory](comparison/original-caller-cost.json), [matched variant material](comparison/).

From a repository containing the pinned research commits, build the production checkout at the revision above with Lean 4.29.1. Give replay its existing Lake library and executable. The script compiles all research modules into a new directory, checks both top declarations with leanchecker, regenerates both ELF controls, invokes both actual writers, checks exact outputs, and probes the refusal.

```sh
python3 "$packet/replay.py" --repo "$history" --product "$production_checkout" \
  --sdk "$lean_4_29_1_bin" --out "$fresh_directory"
```

The fresh research compilation records source, artifact, and direct import hashes in compiled.json. [Frozen compilation bindings](compilation.json.gz), [endpoint axiom audit](audit.txt), [two outputs and refusal](replay-results.json).
