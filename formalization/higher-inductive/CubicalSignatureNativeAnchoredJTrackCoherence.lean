import CubicalSignatureNativeAnchoredJAllReturns
import CubicalSignatureNativeResolutionArrowCoherence
import CubicalSignatureNativeResolvedCodeIdentityFixedArrowJ

namespace NatCubical.Glue.Sections.SignatureNativeAnchoredJTrackCoherence

open BoundSides (CubeSub)
open ConstructorIdentityIntegration (NamedLine)
open SignatureIdentityCompiler (Binder Context MotiveJudgement)
open SignatureNativeResolvedCodeIdentityAnchoredJ (result)
open SignatureNativeAnchoredJAllReturns
  (resultIndex inputIndex chosenReturn chosenReturn_value returnValue_index chosenReturn_input)
open SignatureNativeCodeLinePullbacks (Cylinder endpointMap nameLine nameLine_endpoint readLine)
open SignatureNativeRelativeSectionCubes (pathMap)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownMappingPaths (paths endpoint applyPaths)
open BrownMappingPathFibration (relativeEnds relativeEndsMap)

universe u

noncomputable section

section StrictChange

variable {A D G : Context.{u}} {code : Map G russellUniverse.{u}} (old : Map A G)
  (cap : Map A (Binder.codes code).scope) (over : cap.thenMap (Binder.codes code).forget = old)
  (upper : NamedLine A russellUniverse.{u})
  (starts : ∀ {d} (p : A.At d), ((Binder.codes code).endpoint.apply (cap.apply p)).2 = (upper.endpoint false).apply p)
  (motive : MotiveJudgement (Binder.codes code)) (change : Map D A)

/-- Strict substitution on the supplying argument commutes with the complete anchored computation. -/
theorem result_substitute (side : Bool) :
    ((result (change.thenMap old) (change.thenMap cap) (congrArg change.thenMap over)
      (upper.substitute change) (fun p => starts (change.apply p)) motive).atEnd side).value =
      change.thenMap ((result old cap over upper starts motive).atEnd side).value :=
  Map.equal_of_apply_eq fun _ => rfl

theorem result_final_index : ((result old cap over upper starts motive).atEnd true).value.thenMap (resultIndex motive) =
    inputIndex old upper :=
  (congrArg (fun map => map.thenMap (resultIndex motive))
    (chosenReturn_value old cap over upper starts motive).symm).trans
    ((congrArg (chosenReturn old cap over upper starts motive).thenMap
      (returnValue_index old cap over upper starts motive)).trans
      (congrArg (fun map => map.thenMap (inputIndex old upper))
        (chosenReturn_input old cap over upper starts motive)))

private theorem result_congr_upper {other : NamedLine A russellUniverse.{u}} (same : upper = other)
    (otherStarts : ∀ {d} (p : A.At d), ((Binder.codes code).endpoint.apply (cap.apply p)).2 = (other.endpoint false).apply p) :
    ((result old cap over upper starts motive).atEnd true).value = ((result old cap over other otherStarts motive).atEnd true).value := by
  subst other
  rfl

end StrictChange

section Tracks

variable {A G : Context.{u}} {code : Map G russellUniverse.{u}} (old : Map A G)
  (cap : Map A (Binder.codes code).scope) (over : cap.thenMap (Binder.codes code).forget = old)
  (initial final : Map A russellUniverse.{u})
  (capFace : ∀ {d} (p : A.At d), ((Binder.codes code).endpoint.apply (cap.apply p)).2 = initial.apply p)
  (tracks : NamedLine A (paths russellUniverse.{u}))
  (fixes : ∀ side {d} (p : A.At d), (endpoint russellUniverse.{u} side).apply (tracks.value p) =
    russellUniverse.restrict ((if side then final else initial).apply p) CubeSub.weaken)
  (motive : MotiveJudgement (Binder.codes code))

private def removeClock (A : Context.{u}) : Map (Cylinder A) A := ⟨Prod.fst, fun _ _ => rfl⟩

private def fromPaths {D : Context.{u}} (indexed : Map D (paths russellUniverse.{u})) : NamedLine D russellUniverse.{u} where
  value p := indexed.apply p
  natural p sub := indexed.natural p sub
  endpoint side := indexed.thenMap (endpoint russellUniverse.{u} side)
  end_at _ _ := rfl

private theorem named_equal {D : Context.{u}} {a b : NamedLine D russellUniverse.{u}}
    (values : @a.value = @b.value) (faces : a.endpoint = b.endpoint) : a = b := by
  cases a
  cases b
  cases values
  cases faces
  rfl

include fixes in
private theorem named_face (side : Bool) :
    (nameLine tracks).thenMap (endpoint russellUniverse.{u} side) =
      (removeClock A).thenMap (if side then final else initial) := by
  apply Map.equal_of_apply_eq
  rintro d ⟨p, t⟩
  induction t using Quot.ind with
  | mk t =>
    let sub := substituteNewest (t 0)
    change (endpoint russellUniverse.{u} side).apply ((paths russellUniverse.{u}).restrict (tracks.value p) sub) =
      (if side then final else initial).apply p
    exact ((endpoint russellUniverse.{u} side).natural (tracks.value p) sub).symm.trans
      ((congrArg (fun name => russellUniverse.restrict name sub) (fixes side p)).trans
        ((russellUniverse.compose _ CubeSub.weaken sub).trans
          ((congrArg (russellUniverse.restrict _) (funext fun _ => rfl)).trans (russellUniverse.identity _))))

def upperAt (side : Bool) : NamedLine A russellUniverse.{u} := fromPaths (tracks.endpoint side)

include fixes in
theorem upperAt_face (clock side : Bool) : (upperAt tracks clock).endpoint side = if side then final else initial := by
  change (tracks.endpoint clock).thenMap (endpoint russellUniverse.{u} side) = _
  exact ((congrArg (fun read => read.thenMap (endpoint russellUniverse.{u} side))
    (nameLine_endpoint tracks clock)).symm).trans
    (congrArg (endpointMap A clock).thenMap (named_face initial final tracks fixes side))

private abbrev liftedUpper := fromPaths (nameLine tracks)
private abbrev liftedOld := (removeClock A).thenMap old
private abbrev liftedCap := (removeClock A).thenMap cap
include over in
private theorem liftedOver : (liftedCap cap).thenMap (Binder.codes code).forget = liftedOld old :=
  congrArg (removeClock A).thenMap over
include initial final capFace fixes in
private theorem liftedStarts {d : Nat} (p : (Cylinder A).At d) :
    ((Binder.codes code).endpoint.apply ((liftedCap cap).apply p)).2 = ((liftedUpper tracks).endpoint false).apply p :=
  (capFace p.1).trans ((congrArg (fun map => map.apply p) (named_face initial final tracks fixes false)).symm)

private def cylinderResult : Map (Cylinder A) motive.family.family.total :=
  ((result (liftedOld old) (liftedCap cap) (liftedOver old cap over) (liftedUpper tracks)
    (liftedStarts cap initial final capFace tracks fixes) motive).atEnd true).value

private theorem cylinderIndex :
    (cylinderResult old cap over initial final capFace tracks fixes motive).thenMap (resultIndex motive) =
      (removeClock A).thenMap (inputIndex old (upperAt tracks false)) := by
  refine (result_final_index (liftedOld old) (liftedCap cap) (liftedOver old cap over) (liftedUpper tracks)
    (liftedStarts cap initial final capFace tracks fixes) motive).trans ?_
  apply Map.equal_of_apply_eq
  intro d p
  exact Prod.ext rfl ((congrArg (fun map => map.apply p) (named_face initial final tracks fixes true)).trans
    (congrArg (fun map => map.apply p.1) (upperAt_face initial final tracks fixes false true).symm))

/-- Changing the entire endpoint track by a square fixing its two faces gives a relative comparison of the actual returned members. -/
def compareTracks : RelativeMapHomotopy (inputIndex old (upperAt tracks false)) (resultIndex motive) where
  line p := (readLine (cylinderResult old cap over initial final capFace tracks fixes motive)).value p
  natural p sub := (readLine (cylinderResult old cap over initial final capFace tracks fixes motive)).natural p sub
  lineAt p := (congrArg (fun read => read.apply (A.restrict p CubeSub.weaken, Quot.mk _ (fun _ => .literal 0 true)))
    (cylinderIndex old cap over initial final capFace tracks fixes motive)).trans
      ((inputIndex old (upperAt tracks false)).natural p CubeSub.weaken).symm

include initial final capFace fixes in
private theorem upperAt_starts (side : Bool) {d : Nat} (p : A.At d) :
    ((Binder.codes code).endpoint.apply (cap.apply p)).2 = ((upperAt tracks side).endpoint false).apply p :=
  (capFace p).trans (congrArg (fun map => map.apply p) (upperAt_face initial final tracks fixes side false).symm)

theorem compareTracks_end (side : Bool) :
    ((compareTracks old cap over initial final capFace tracks fixes motive).atEnd side).value =
      ((result old cap over (upperAt tracks side) (upperAt_starts cap initial final capFace tracks fixes side) motive).atEnd true).value := by
  let frame := endpointMap A side
  let named := cylinderResult old cap over initial final capFace tracks fixes motive
  refine (Map.equal_of_apply_eq (fun p => (readLine named).end_at p side)).trans ?_
  refine (result_substitute (liftedOld old) (liftedCap cap) (liftedOver old cap over) (liftedUpper tracks)
    (liftedStarts cap initial final capFace tracks fixes) motive frame true).symm.trans ?_
  have reads : (liftedUpper tracks).substitute frame = upperAt tracks side :=
    congrArg fromPaths (nameLine_endpoint tracks side)
  exact result_congr_upper old cap over _ _ motive reads (upperAt_starts cap initial final capFace tracks fixes side)

end Tracks

section CompareSigned

variable {A E R : Context.{u}} {project : Map E R} {requested : Map A (relativeEnds project)}
  (comparison : RelativeMapHomotopy requested (relativeEndsMap project)) (classifier : Map E russellUniverse.{u})

private def reorient : Map (paths E) (paths russellUniverse.{u}) where
  apply path := classifier.apply (E.restrict path (reverseLineSub _))
  natural path sub := (classifier.natural _ sub.lift).trans
    (congrArg classifier.apply (restrict_reverseLine_lift E path sub))

private theorem reorient_face {d : Nat} (q : (paths E).At d) (side : Bool) :
    (endpoint russellUniverse.{u} side).apply ((reorient classifier).apply q) =
      classifier.apply ((endpoint E (!side)).apply q) :=
  (classifier.natural _ (CubeSub.close side)).trans
    (congrArg classifier.apply (restrict_reverseLine_close E q side))

/-- Evaluate every track of a fixed-endpoint square in the actual classifier, in the orientation of the written cap. -/
def comparisonTracks : NamedLine A (paths russellUniverse.{u}) where
  value p := (reorient classifier).apply (comparison.line p)
  natural p sub := ((reorient classifier).natural _ sub.lift).trans
    (congrArg (reorient classifier).apply (comparison.natural p sub))
  endpoint side := (comparison.atEnd side).value.thenMap (reorient classifier)
  end_at p side := (reorient classifier).natural (comparison.line p) (CubeSub.close side)

theorem comparisonTracks_fixes (side : Bool) {d : Nat} (p : A.At d) :
    (endpoint russellUniverse.{u} side).apply ((comparisonTracks comparison classifier).value p) =
      russellUniverse.restrict (((upperAt (comparisonTracks comparison classifier) true).endpoint side).apply p) CubeSub.weaken := by
  let atFace := fun (n : (relativeEnds project).At (d+1)) => classifier.apply (n.point (!side))
  have stays := congrArg atFace (comparison.lineAt p)
  have edge := congrArg (fun (n : (relativeEnds project).At d) => classifier.apply (n.point (!side)))
    ((comparison.atEnd true).over p)
  have ends := reorient_face classifier ((comparison.atEnd true).value.apply p) side
  exact (reorient_face classifier (comparison.line p) side).trans (stays.trans
    (((classifier.natural _ CubeSub.weaken).symm).trans
      (congrArg (fun name => russellUniverse.restrict name CubeSub.weaken) (edge.symm.trans ends.symm))))

end CompareSigned

section NativeMotion

open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixCodeJSource (Elimination)
open SignatureNativePrefixCodeLineModels (Model Arrow)
open SignatureNativeLocalizedDecodedPoint (Checked)
open SignatureNativeResolvedCodeIdentityInstallation (bound ends header next)
open SignatureNativeResolutionArrowCoherence (selectedChoices signedArrow signedComparison signedComparison_end)
open SignatureNativeResolvedCodeIdentityFixedArrowJ (upperClassifier choiceTrack upperLine)

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}
  {first last : RawTerm} (lower : Checked host site first) (upper : Checked host site last)
  {X Y : Model (ends lower upper)} (arrow : Arrow X Y) (side : Bool)

private abbrev nativePaths : SignatureNativePrefixPaths.Paths (next lower upper).carrier := (next lower upper).paths
private abbrev signed := signedArrow (P := nativePaths lower upper) arrow side

def signedTracks :=
  comparisonTracks (signedComparison (selectedChoices lower upper) arrow side) (upperClassifier lower upper Y)

theorem signedTracks_arrow : upperAt (signedTracks lower upper arrow side) true =
    upperLine lower upper (signed lower upper arrow side) := by
  refine (congrArg (fun map => fromPaths (map.thenMap (reorient (upperClassifier lower upper Y))))
    ((signedComparison_end (selectedChoices lower upper) arrow side true).trans (ite_eq_left rfl))).trans ?_
  refine named_equal rfl (funext fun sign => Map.equal_of_apply_eq fun p => ?_)
  exact (upperClassifier lower upper Y).natural ((choiceTrack lower upper (signed lower upper arrow side)).line p)
    (CubeSub.close sign)

variable {start motive method endpointTerm : RawTerm}
  (found : Elimination host (scope.bind (header lower upper).type) start motive method endpointTerm (.variable 0))

private abbrev signedOld := SignatureNativeResolvedCodeIdentityFixedArrowJ.old lower upper (signed lower upper arrow side)
private abbrev signedCap := SignatureNativeResolvedCodeIdentityFixedArrowJ.cap lower upper (signed lower upper arrow side) found
private abbrev signedOver := SignatureNativeResolvedCodeIdentityFixedArrowJ.over lower upper (signed lower upper arrow side) found
private theorem signedStarts {d : Nat} (p : ((bound lower upper).input.space (nativePaths lower upper arrow).apex).At d) :
    ((Binder.codes found.first.name).endpoint.apply ((signedCap lower upper arrow side found).apply p)).2 =
      ((upperLine lower upper (signed lower upper arrow side)).endpoint false).apply p :=
  SignatureNativeResolvedCodeIdentityFixedArrowJ.starts lower upper (signed lower upper arrow side) found p

private theorem signedCap_face {d : Nat} (p : ((bound lower upper).input.space (nativePaths lower upper arrow).apex).At d) :
    ((Binder.codes found.first.name).endpoint.apply ((signedCap lower upper arrow side found).apply p)).2 =
      ((upperAt (signedTracks lower upper arrow side) true).endpoint false).apply p :=
  (signedStarts lower upper arrow side found p).trans
    (congrArg (fun (line : NamedLine _ russellUniverse.{u}) => (line.endpoint false).apply p)
      (signedTracks_arrow lower upper arrow side).symm)

private theorem signedTracks_fixed (endSide : Bool) {d : Nat} (p : ((bound lower upper).input.space (nativePaths lower upper arrow).apex).At d) :
    (endpoint russellUniverse.{u} endSide).apply ((signedTracks lower upper arrow side).value p) =
      russellUniverse.restrict ((if endSide then (upperAt (signedTracks lower upper arrow side) true).endpoint true
        else (upperAt (signedTracks lower upper arrow side) true).endpoint false).apply p) CubeSub.weaken := by
  cases endSide <;> exact comparisonTracks_fixes (signedComparison (selectedChoices lower upper) arrow side)
    (upperClassifier lower upper Y) _ p

/-- The signed whole-motion comparison acts on the original fixed-start result and preserves its entire final index. -/
def signedResult :=
  compareTracks (signedOld lower upper arrow side) (signedCap lower upper arrow side found) (signedOver lower upper arrow side found)
    ((upperAt (signedTracks lower upper arrow side) true).endpoint false)
    ((upperAt (signedTracks lower upper arrow side) true).endpoint true)
    (signedCap_face lower upper arrow side found) (signedTracks lower upper arrow side) (signedTracks_fixed lower upper arrow side)
    found.fixed.premises.data

theorem signedResult_arrow : ((signedResult lower upper arrow side found).atEnd true).value =
    ((SignatureNativeResolvedCodeIdentityFixedArrowJ.transportedResult lower upper (signed lower upper arrow side) found).atEnd true).value :=
  (compareTracks_end (signedOld lower upper arrow side) (signedCap lower upper arrow side found) (signedOver lower upper arrow side found)
    _ _ (signedCap_face lower upper arrow side found) _ (signedTracks_fixed lower upper arrow side) found.fixed.premises.data true).trans
    (result_congr_upper (signedOld lower upper arrow side) (signedCap lower upper arrow side found)
      (signedOver lower upper arrow side found) _ _ found.fixed.premises.data (signedTracks_arrow lower upper arrow side)
      (signedStarts lower upper arrow side found))

end NativeMotion

end
end NatCubical.Glue.Sections.SignatureNativeAnchoredJTrackCoherence
