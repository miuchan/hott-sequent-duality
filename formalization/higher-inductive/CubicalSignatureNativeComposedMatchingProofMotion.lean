import CubicalSignatureNativeMatchingProofMotion
import CubicalSignatureNativePrefixUniverseMatchingComposition
import CubicalSignatureNativeAnchoredJRequestReplay

namespace NatCubical.Glue.Sections.SignatureNativeComposedMatchingProofMotion

open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BoundSides (CubeSub)
open SignatureIdentityCompiler (Binder Context)
open BrownMappingPaths (paths endpoint applyPaths constant)
open BrownDenominators (UniformFillers)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixUniverseModels (matchingMap matchingTarget)
open SignatureNativePrefixUniverseMatchingComposition (compositionIso request)
open SignatureNativeMarkedJMethodComparison (sameMatching)
open SignatureNativeRelativeSectionCubes (join join_end pathMap)
open SignatureNativeCheckedWholeProofAlignment (Alignment upper)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {arity : Shape P.paths}
  {X Y Z : (P.adjoinUniverse arity).models.Obj}
  (f : (P.adjoinUniverse arity).models.Hom X Y)
  (g : (P.adjoinUniverse arity).models.Hom Y Z)

/-- Retain the original earlier argument and apply the second arrow
    to the actual first matching observation. -/
def drop : Map (matchingTarget f) (matchingTarget (f.thenMap g)) :=
  (compositionIso f g).forward.thenMap ((matchingMap g).pullbackProjection (request f g))

theorem drop_matches : (matchingMap f).thenMap (drop f g) = matchingMap (f.thenMap g) :=
  rfl

/-- The relative matching test on the second arrow lifts original
    faces of the entire first matching observation over the composite. -/
def dropUniform (marked : (P.adjoinUniverse arity).Marked g) :
    UniformFillers (over := drop f g) Cofibrations.original :=
  let chart := compositionIso f g
  let leg := (matchingMap g).pullbackProjection (request f g)
  UniformFillers.retract (larger := leg)
    { intoDomain := chart.forward
      backDomain := chart.backward
      intoBase := Map.identityMap _
      backBase := Map.identityMap _
      intoSquare _ := rfl
      backSquare point := congrArg leg.apply (chart.forward_backward point)
      domainCancel := chart.backward_forward
      baseCancel _ := rfl }
    ((Classical.choice marked.2).pullback (request f g))

section Track

variable {A : Context.{u}} (before after : Map A X.total) (base : Map A (arity.space X.old))
  (beforeOver : before.thenMap X.projection = base) (afterOver : after.thenMap X.projection = base)
  (common : before.thenMap (f.thenMap g).value.value = after.thenMap (f.thenMap g).value.value)
  (marked : (P.adjoinUniverse arity).Marked g)

abbrev compositeRequest : Map A (matchingTarget (f.thenMap g)) :=
  before.thenMap (matchingMap (f.thenMap g))

private def trackLine : RelativeMapHomotopy (compositeRequest f g before) (drop f g) :=
  join (dropUniform f g marked) (compositeRequest f g before)
    (before.thenMap (matchingMap f)) (after.thenMap (matchingMap f)) rfl
    ((sameMatching (f.thenMap g) base before after beforeOver afterOver common).symm)

/-- Construct the whole first matching trajectory using the native
    second relative mark. The two first matching observations may differ. -/
def track : Map A (paths (matchingTarget f)) :=
  pathMap (compositeRequest f g before) (trackLine f g before after base beforeOver afterOver common marked)

theorem track_end (side : Bool) :
    (track f g before after base beforeOver afterOver common marked).thenMap (endpoint _ side) =
      (if side then after else before).thenMap (matchingMap f) := by
  have reads := join_end (dropUniform f g marked) (compositeRequest f g before)
    (before.thenMap (matchingMap f)) (after.thenMap (matchingMap f)) rfl
    ((sameMatching (f.thenMap g) base before after beforeOver afterOver common).symm) side
  cases side <;> exact reads

/-- Every cube of the computed trajectory has the stationary composite
    observation, including the original earlier argument. -/
theorem track_projects :
    (track f g before after base beforeOver afterOver common marked).thenMap (applyPaths (drop f g)) =
      (compositeRequest f g before).thenMap (constant _) :=
  Map.equal_of_apply_eq fun point => (trackLine f g before after base beforeOver afterOver common marked).lineAt point

include beforeOver afterOver marked in
/-- With the second original mark, agreement of the final observation
    characterizes the existence of a first matching path stationary
    over the composite request and with the prescribed endpoints. -/
theorem common_iff_stationary :
    before.thenMap (f.thenMap g).value.value = after.thenMap (f.thenMap g).value.value ↔
      ∃ line : RelativeMapHomotopy (compositeRequest f g before) (drop f g),
        (line.atEnd false).value = before.thenMap (matchingMap f) ∧
        (line.atEnd true).value = after.thenMap (matchingMap f) := by
  constructor
  · intro agreement
    exact ⟨trackLine f g before after base beforeOver afterOver agreement marked,
      track_end f g before after base beforeOver afterOver agreement marked false,
      track_end f g before after base beforeOver afterOver agreement marked true⟩
  · rintro ⟨line, _, arrive⟩
    apply Map.equal_of_apply_eq
    intro d point
    have same : (compositeRequest f g before).apply point =
        (compositeRequest f g after).apply point :=
      ((line.atEnd true).over point).symm.trans
        (congrArg (fun m => (drop f g).apply (m.apply point)) arrive)
    exact congrArg (fun value => value.val.1) same

end Track

section SourceRead

open BasedIdentity (PointedFamily)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureSurface (Synthesized)
open SignatureNativePrefixCodeJSource (Elimination)

/-- Read every coordinate of the original bound code proof. -/
def binderWhole {G : Context.{u}} (code : Map G russellUniverse.{u}) :
    Map (Binder.codes code).scope (paths russellUniverse.{u}) :=
  ⟨fun point => point.path.2, fun _ _ => rfl⟩

private theorem binder_ext {G : Context.{u}} {code : Map G russellUniverse.{u}} {d : Nat}
    {p q : (Binder.codes code).scope.At d} (parameter : p.parameter = q.parameter)
    (line : (binderWhole code).apply p = (binderWhole code).apply q) : p = q :=
  PointedFamily.Based.equal parameter
    (Sigma.ext (p.along.trans ((congrArg (fun value => G.restrict value CubeSub.weaken) parameter).trans q.along.symm))
      (heq_of_eq line))

variable {host : Host.{u}} {scope : Scope.{u}} {proof : RawTerm}
  {start motive method reached start' motive' method' reached' : RawTerm}
  (original : Elimination host scope start motive method reached proof)
  (rechecked : Elimination host scope start' motive' method' reached' proof)

/-- Read the whole proof selected by this actual accepted kernel call. -/
def checkedWhole : Map scope.total (paths russellUniverse.{u}) :=
  ⟨original.selected.line.value, original.selected.line.natural⟩

theorem checkedWhole_reads :
    original.selected.arguments.identity.thenMap (binderWhole original.first.name) = checkedWhole original :=
  Map.equal_of_apply_eq fun point => original.selected.arguments_whole point

private def readCodePath (value : Synthesized scope.total) : Option (Map scope.total (paths russellUniverse.{u})) :=
  match value with
  | .codePath type proof =>
    let line := SignatureLexical.largeLine type proof
    some ⟨line.value, line.natural⟩
  | _ => none

/-- Rechecking the same written operand keeps the whole code proof,
    even when the motive, method and expected endpoints differ. -/
theorem checkedWhole_agrees : checkedWhole original = checkedWhole rechecked :=
  Option.some.inj (congrArg (Option.bind · readCodePath)
    (original.selected_path_checked.symm.trans rechecked.selected_path_checked))

variable {A G : Context.{u}} {code : Map G russellUniverse.{u}}
  (before after : Map A X.total) (base : Map A (arity.space X.old))
  (beforeOver : before.thenMap X.projection = base) (afterOver : after.thenMap X.projection = base)
  {index : Map (arity.space Z.old) G}
  (reader : FamilyMap Z.projection (Binder.codes code).forget index)
  (cartesian : reader.Lift)

/-- Use the final native carrier and its written Cartesian proof reader
    to observe the original whole code path. -/
abbrev observe (name : Map A X.total) :=
  ((name.thenMap (f.thenMap g).value.value).thenMap reader.value).thenMap (binderWhole code)

include beforeOver afterOver cartesian in
private theorem common_of_whole_reads (sameWhole : observe f g reader before = observe f g reader after) :
    before.thenMap (f.thenMap g).value.value = after.thenMap (f.thenMap g).value.value := by
  apply Map.equal_of_apply_eq
  intro d point
  let move := f.thenMap g
  let a := move.value.value.apply (before.apply point)
  let b := move.value.value.apply (after.apply point)
  have over : Z.projection.apply a = Z.projection.apply b :=
    (move.value.over (before.apply point)).trans
      ((congrArg (fun m => (arity.change move.old).apply (m.apply point)) (beforeOver.trans afterOver.symm)).trans
        (move.value.over (after.apply point)).symm)
  apply cartesian.ext over
  apply binder_ext
  · exact (reader.over a).trans ((congrArg index.apply over).trans (reader.over b).symm)
  · exact congrArg (fun m => m.apply point) sameWhole

include beforeOver afterOver cartesian in
/-- An actual Cartesian reader and the checked original operand
    reflect agreement of the final native matching observations. -/
theorem common_from_checked (lexical : Map A scope.total)
    (originalRead : observe f g reader before = lexical.thenMap (checkedWhole original))
    (recheckedRead : observe f g reader after = lexical.thenMap (checkedWhole rechecked)) :
    before.thenMap (f.thenMap g).value.value = after.thenMap (f.thenMap g).value.value :=
  common_of_whole_reads f g before after base beforeOver afterOver reader cartesian
    (originalRead.trans
      ((congrArg (fun line => lexical.thenMap line) (checkedWhole_agrees original rechecked)).trans recheckedRead.symm))

section Replayed

open SignatureKaposiKovacsExternalParameterReplay (ScopeChange)
open SignatureNativeAnchoredJCheckedRequests (Written Checked)
open SignatureNativeAnchoredJRequestReplay (Replayed)

variable {source target : Host.{u}} {earlier later : Scope.{u}} (move : ScopeChange earlier later)
  {written : Written} (checked : Checked source earlier written)
  (replayed : Replayed (target := target) move checked)

/-- The actual lexical replay keeps the whole original checked proof. -/
theorem checkedWhole_replays :
    checkedWhole replayed.checked.call = move.rename.change.thenMap (checkedWhole checked.call) :=
  Map.equal_of_apply_eq fun point => congrArg (fun line => line.value point) replayed.proof

include beforeOver afterOver cartesian in
/-- A checked replay under the actual lexical renaming gives the same
    final native observation through the chosen Cartesian reader. -/
theorem common_from_replayed (lexical : Map A later.total)
    (originalRead : observe f g reader before = (lexical.thenMap move.rename.change).thenMap (checkedWhole checked.call))
    (replayedRead : observe f g reader after = lexical.thenMap (checkedWhole replayed.checked.call)) :
    before.thenMap (f.thenMap g).value.value = after.thenMap (f.thenMap g).value.value :=
  common_of_whole_reads f g before after base beforeOver afterOver reader cartesian
    (originalRead.trans ((congrArg (fun line => lexical.thenMap line)
      (checkedWhole_replays move checked replayed).symm).trans replayedRead.symm))

end Replayed

end SourceRead

section Checked

variable {A G : Context.{u}} {code : Map G russellUniverse.{u}}
  (previous : Map A G) (first last : Map A (Binder.codes code).scope)

/-- The original proof values have a common composite observation.
    The two endpoint names and the lexical previous argument are read
    through that composite matching request. -/
structure Reads where
  before : Map A X.total
  after : Map A X.total
  base : Map A (arity.space X.old)
  beforeOver : before.thenMap X.projection = base
  afterOver : after.thenMap X.projection = base
  common : before.thenMap (f.thenMap g).value.value = after.thenMap (f.thenMap g).value.value
  read : Map X.total (Binder.codes code).scope
  previousRead : Map (matchingTarget (f.thenMap g)) G
  upperRead : Map (matchingTarget (f.thenMap g)) russellUniverse.{u}
  read_previous : read.thenMap (Binder.codes code).forget = (matchingMap (f.thenMap g)).thenMap previousRead
  read_upper : read.thenMap (upper code) = (matchingMap (f.thenMap g)).thenMap upperRead
  first_exact : before.thenMap read = first
  last_exact : after.thenMap read = last
  previous_exact : (before.thenMap (matchingMap (f.thenMap g))).thenMap previousRead = previous

variable {previous first last} (data : Reads f g previous first last)
  (secondMarked : (P.adjoinUniverse arity).Marked g)

private abbrev chosenTrack := track f g data.before data.after data.base data.beforeOver data.afterOver data.common secondMarked

private theorem stationary {K : Context.{u}} (reader : Map (matchingTarget (f.thenMap g)) K) :
    (chosenTrack f g data secondMarked).thenMap (applyPaths ((drop f g).thenMap reader)) =
      ((compositeRequest f g data.before).thenMap reader).thenMap (constant K) :=
  Map.equal_of_apply_eq fun point =>
    let read := track_projects f g data.before data.after data.base data.beforeOver data.afterOver data.common secondMarked
    (congrArg (fun m : Map A (paths (matchingTarget (f.thenMap g))) => reader.apply (m.apply point)) read).trans
      (reader.natural ((compositeRequest f g data.before).apply point) CubeSub.weaken).symm

/-- The required moving request is computed, with exact endpoint and
    stationarity equations, from the second marked matching map. -/
def observations : SignatureNativeMatchingProofMotion.Observations (matchingMap f) previous first last where
  before := data.before
  after := data.after
  read := data.read
  previousRead := (drop f g).thenMap data.previousRead
  upperRead := (drop f g).thenMap data.upperRead
  read_previous := data.read_previous
  read_upper := data.read_upper
  first_exact := data.first_exact
  last_exact := data.last_exact
  track := chosenTrack f g data secondMarked
  track_end := track_end f g data.before data.after data.base data.beforeOver data.afterOver data.common secondMarked
  track_previous := (stationary f g data secondMarked data.previousRead).trans
    (congrArg (fun m => m.thenMap (constant G)) data.previous_exact)
  track_upper := (stationary f g data secondMarked data.upperRead).trans
    (congrArg (fun m => m.thenMap (constant russellUniverse))
      ((congrArg (fun m => data.before.thenMap m) data.read_upper.symm).trans
        (congrArg (fun m => m.thenMap (upper code)) data.first_exact)))

/-- Lift the computed matching request through the first original
    mark, preserving the two checked code endpoints and previous argument. -/
def alignment (firstMarked : (P.adjoinUniverse arity).Marked f) : Alignment previous first last :=
  SignatureNativeMatchingProofMotion.alignmentOfMarked f firstMarked (observations f g data secondMarked)

end Checked

end
end NatCubical.Glue.Sections.SignatureNativeComposedMatchingProofMotion
