# Lean module guide

The standalone code uses Lean 4.36.0. Files are grouped by subject and keep their existing Lean module names. Imports and `--target` use the filename stem.

| Directory | Contents | Entry points |
| --- | --- | --- |
| [syntax](syntax/) | Syntactic categories with families, the dependent sequent comparison, and localization | [Structural isomorphism](syntax/SyntacticCwFHoTTSequentStructuralIsomorphism.lean) · [Dependent pullbacks](syntax/SyntacticCwFHoTTJudgmentalPullbacks.lean) · [Path limits](syntax/SyntacticCwFHoTTJudgmentalPathLimits.lean) |
| [cuts](cuts/) | Cut schedules, dependent cuts, and certificates | [Cut certificates](cuts/ReadyCutCertificates.lean) |
| [arithmetic](arithmetic/) | Natural-number syntax and computation with faces and substitutions | [Bounded computation](arithmetic/NatBoundComplete.lean) |
| [cubical](cubical/) | Cubical types, Kan composition, Glue, and native reduction | [Completed judgment execution](cubical/CubicalNativeCompletedJudgementExecution.lean) · [Reached-proof inspections](cubical/CubicalNativeExactReachableExecution.lean) · [Registered endpoint replay](cubical/CubicalNativeRegisteredEndpointReplay.lean) |
| [higher-inductive](higher-inductive/) | Constructor signatures, matching diagrams, model comparisons, and localization | [Kaposi–Kovács telescope](higher-inductive/CubicalSignatureKaposiKovacsDeclarativeTelescope.lean) · [Mixed checked histories](higher-inductive/CubicalSignatureNativeMixedCheckedClockHistory.lean) · [Whole-clock homotopy](higher-inductive/CubicalSignatureNativeWholeClockHomotopy.lean) · [Checked torus comparison](higher-inductive/CubicalSignatureNativeCheckedTorusCategoricalEquivalence.lean) |

The completed judgment entry proves a terminal-result theorem for its accepted judgments. The reached-proof and registered replay entries provide executable searches relative to their readers. Their returned traces are certified, and a search can return a typed pending request when a reader has no answer. These interfaces express the hypotheses of the corresponding results.

## Check the standalone modules

Run from the repository root with Python 3.10 or newer and Lean installed through Elan.

```sh
python3 scripts/check-lean.py --jobs 4 --olean-dir output/lean
```

The checker verifies imports, compiles dependencies before their callers, and treats warnings as errors. The optional `--olean-dir` cache stores content digests for reuse when a module and its dependencies have the same sources. Omit it for a clean build in a temporary directory. To check one result and its dependencies, pass its module name.

```sh
python3 scripts/check-lean.py --target SyntacticCwFHoTTSequentStructuralIsomorphism
```

## Optional Mathlib comparison

The simplicial comparison uses Mathlib v4.36.0 and checks standard simplices, horns, homotopies, and boundary–horn products. It is outside the standalone build. [Simplicial comparison](mathlib/CubicalSignatureMathlibSimplicial.lean)

With `paper_root` set to the absolute path of this checkout and `mathlib_checkout` set to a Mathlib v4.36.0 checkout whose dependencies are built, run:

```sh
native_oleans=$(mktemp -d)
python3 "$paper_root/scripts/check-lean.py" \
  --target CubicalSignatureSimplicialHornProductReduction --olean-dir "$native_oleans"
cd "$mathlib_checkout"
lake env sh -c 'export LEAN_PATH="$1:$LEAN_PATH"; exec lean -DwarningAsError=true "$2"' \
  sh "$native_oleans" "$paper_root/formalization/mathlib/CubicalSignatureMathlibSimplicial.lean"
```
