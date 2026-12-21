import CubicalSignatureNativeNonCartesianLineReindexObstruction
import CubicalSignatureNativeStrictFibreCharts
import CubicalSignatureNativeDiscreteSpanProfiles
import SyntacticCwFHammockComponentActions

namespace NatCubical.Glue.Sections.SignatureNativeUnmarkedTerminalEvaluationObstruction

open SignatureIdentityCompiler (Context)
open SignatureNativeGuardedCellCorners (onePoint)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (external)
open SignatureNativePrefixUniverseShapes (weaken)
open SignatureNativePrefixCodeLineModels (Endpoint Model Arrow pairEndpoints)
open SignatureNativeNonCartesianLineReindexObstruction (both opposing stationary)
open SignatureNativeCodeLineFixedFibre (fixedEnds install read readMove)
open SignatureNativeFixedCodeLineTransport (Line Move transportSpan transportMove)
open SignatureNativeCheckedTwoPointsFree (labels label)
open SignatureNativeDiscreteSpanProfiles (read_legs read_natural)
open SignatureNativeStrictFibreCharts (Lines)
open SignatureMarkedRowCartesianLifts (baseArrow baseArrow_heq objectRead)
open SignatureMarkedRowFibreReduction (fibre)
open SignatureNativeMarkedTransportRowReduction (lineProjection)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Inverse)
open SignatureSimplicialFibrantReduction (nativeRealization)
open SignatureSimplicialRealization (Simplicial)
open SyntacticCwF.Hammock
open RoofNerves

universe u j

noncomputable section

section ReadFibre

variable {K : Context.{u}} {P : Prefix K} {S : SignatureNativePrefixExpressions.Shape P.paths}
  {ends : Bool → Endpoint S} {old : P.models.Obj}

private def readLine (X : (Lines ends old).Obj) : Line (fixedEnds ends old) :=
  X.property ▸ read ends X.val

private theorem readLine_install (X : (Lines ends old).Obj) : install ends old (readLine X) = X.val := by
  rcases X with ⟨X, h⟩
  change X.old = old at h
  cases h
  exact SignatureNativeCodeLineFixedFibre.install_read ends X

private def retagArrow {X Y X' Y' : Model ends} (left : X = X') (right : Y = Y') (f : Arrow X Y) : Arrow X' Y' := by
  cases left
  cases right
  exact f

private theorem retagArrow_base {X Y X' Y' : Model ends} (left : X = X') (right : Y = Y') (f : Arrow X Y) :
    HEq (retagArrow left right f).native.old f.native.old := by
  cases left
  cases right
  rfl

private def readFibreMove {X Y : (Lines ends old).Obj} (f : (Lines ends old).Hom X Y) :
    Move (fixedEnds ends old) (readLine X) (readLine Y) := by
  let m := retagArrow (readLine_install X).symm (readLine_install Y).symm f.val
  have base := (retagArrow_base (readLine_install X).symm (readLine_install Y).symm f.val).trans
    ((baseArrow_heq _ X.property Y.property f.val).trans (heq_of_eq f.property))
  exact readMove ⟨m, eq_of_heq base⟩

end ReadFibre

private abbrev base : Context.{0} := onePoint.{1}
private abbrev native := Prefix.native base
private abbrev arity := external native.paths base
private abbrev pair := (native.adjoinUniverse arity).adjoinUniverse (weaken arity arity)
private abbrev shape : SignatureNativePrefixExpressions.Shape pair.paths :=
  SignatureNativePrefixCodeLineModels.pairArity arity
private abbrev ends : Bool → Endpoint shape := pairEndpoints arity
private abbrev fixed : Bool → SignatureNativeUniverseRoofs.Model base := fixedEnds (P := pair) ends both
private abbrev earlier := SignatureNativeMarkedTransportRowLifts.earlierLine (P := pair) (S := shape) ends

private def anyEarlier : Marking pair.models :=
  ⟨fun _ => True, fun _ => trivial, fun _ _ => trivial⟩

/-- The original earlier chain has the same held model at both
vertices, joined by the actual opposing-label substitution. -/
def chain : Functor (Nerve.ordinal 1) pair.models :=
  (markedArrowColumn anyEarlier opposing trivial).diagram

abbrev Row := fibre (lineProjection ends (Nerve.ordinal 1)) chain
abbrev Last := Lines ends both

private theorem chain_obj (i : Fin 2) : chain.obj i = both := by
  cases i using Fin.cases <;> rfl

private def rowRead (X : Row.Obj) (i : Fin 2) : Last.Obj :=
  ⟨X.val.obj i, (objectRead earlier X.property i).trans (chain_obj i)⟩

private theorem horizontally {X : Row.Obj} {i k : Fin 2} (f : (Nerve.ordinal 1).Hom i k) :
    HEq (X.val.map f).native.old (chain.map f) := by
  have point {T : Functor (Nerve.ordinal 1) pair.models}
      (given : X.val.comp earlier = T) :
      HEq (X.val.map f).native.old (T.map f) := by
    cases given
    rfl
  exact point X.property

private theorem vertically {X Y : Row.Obj} (f : Row.Hom X Y) (i : Fin 2) :
    HEq (f.val.component i).native.old (pair.models.id both) := by
  have point {U V : Functor (Nerve.ordinal 1) pair.models}
      (before : X.val.comp earlier = U) (after : Y.val.comp earlier = V)
      (g : SignatureMarkedDiagramRows.Move (Nerve.ordinal 1) (SignatureNativeMarkedTransportRowLifts.earlierMarks (P := pair)) U V)
      (agrees : baseArrow (lineProjection ends (Nerve.ordinal 1)) before after f.val = g) :
      HEq (f.val.component i).native.old (g.component i) := by
    cases before
    cases after
    exact heq_of_eq (congrArg (fun m => m.component i) agrees)
  have sameIdentity {A D : pair.models.Obj} (h : A = D) : HEq (pair.models.id A) (pair.models.id D) := by
    cases h
    rfl
  exact (point X.property Y.property
    ((SignatureMarkedDiagramRows.category (Nerve.ordinal 1)
      (SignatureNativeMarkedTransportRowLifts.earlierMarks (P := pair))).id chain) f.property).trans
      (sameIdentity (chain_obj i))

/-- Terminal evaluation on the actual strict fibre over the unmarked
one-arrow diagram. -/
def evaluation : Functor Row Last where
  obj X := rowRead X 1
  map {X Y} f := ⟨f.val.component 1,
    eq_of_heq ((baseArrow_heq _ (rowRead X 1).property (rowRead Y 1).property _).symm.trans (vertically f 1))⟩
  map_id _ := rfl
  map_comp _ _ := rfl

private abbrev spanOf (X : Line fixed) := transportSpan fixed X
private abbrev lowerLabel := (label base false).apply (d := 0) PUnit.unit
private abbrev VaryingArrow (X Y : Line fixed) := Arrow (install (P := pair) ends both X) (install (P := pair) ends both Y)
private abbrev spanCentre (X : Line fixed) := (Classical.choice ((spanOf X).cover false)).contractedFibres
private abbrev probe (X : Line fixed) := (spanCentre X).centre.apply lowerLabel

private def upperRead (X : Line fixed) {d : Nat} (p : (spanOf X).apex.family.total.At d) : Bool :=
  (((spanOf X).leg true).value.apply p).2.down

private theorem sameFibre (X : Line fixed) {d : Nat} (p : (spanOf X).apex.family.total.At d) :
    upperRead X p = upperRead X ((spanCentre X).centre.apply (((spanOf X).leg false).value.apply p)) := by
  let tray := (spanCentre X).line p
  have face (side : Bool) : upperRead X ((spanOf X).apex.family.total.restrict tray (BoundSides.CubeSub.close side)) = upperRead X tray :=
    (congrArg (fun q : (labels base).family.total.At d => q.2.down)
      (((spanOf X).leg true).value.natural tray (BoundSides.CubeSub.close side))).symm
  exact ((congrArg (upperRead X) ((spanCentre X).upper p)).symm.trans (face true)).trans
    ((face false).symm.trans (congrArg (upperRead X) ((spanCentre X).lower p)))

/-- Read the actual transport of false using the whole strict span. -/
def detect (X : Line fixed) : Bool :=
  upperRead X (probe X)

private theorem detect_natural {X Y : Line fixed} (f : Move fixed X Y) : detect X = detect Y := by
  let t := transportMove fixed f
  let p := probe X
  let q := t.value.value.apply p
  have lower : ((spanOf Y).leg false).value.apply q = lowerLabel :=
    (congrArg (fun m => m.value.apply p) (t.commutes false)).trans ((spanCentre X).sectionAt lowerLabel)
  have upper : upperRead Y q = detect X :=
    congrArg (fun p : (labels base).family.total.At 0 => p.2.down)
      (congrArg (fun m => m.value.apply p) (t.commutes true))
  exact upper.symm.trans ((sameFibre Y q).trans (congrArg (fun x => upperRead Y ((spanCentre Y).centre.apply x)) lower))

private theorem reaches_opposite (X Y : Line fixed) (f : VaryingArrow X Y)
    (earlier : f.native.old = opposing) : detect Y = true := by
  let point := probe X
  let named := (SignatureNativeVaryingReedySpans.transport (P := pair) ends).map f
  let target := named.middle.value.value.apply point
  have atSign (side : Bool) :
      ((spanOf Y).leg side).value.apply target = ((ends side).change opposing).value.apply (((spanOf X).leg side).value.apply point) := by
    let source := install (P := pair) ends both X
    have reached := congrArg (fun m => m.value.value.apply point) (named.signed side)
    have read := congrArg (fun m => m.apply target)
      (SignatureNativeCodeLineFixedFibre.fixedLeg (P := pair) (ends := ends) (old := both) Y side)
    have changed := congrArg (fun e => ((ends side).change e).value.apply
      ((SignatureNativeVaryingCodeLineSpans.endpointArrow (P := pair) source side).value.value.apply point)) earlier
    have initial := congrArg (fun m => m.apply point)
      (SignatureNativeCodeLineFixedFibre.fixedLeg (P := pair) (ends := ends) (old := both) X side)
    exact read.symm.trans (reached.trans (changed.trans (congrArg (((ends side).change opposing).value.apply) initial)))
  have lower : ((spanOf Y).leg false).value.apply target = lowerLabel := atSign false
  have upper : upperRead Y target = true :=
    congrArg (fun p : (labels base).family.total.At 0 => p.2.down) (atSign true)
  exact ((sameFibre Y target).trans
    (congrArg (fun x => upperRead Y ((spanCentre Y).centre.apply x)) lower)).symm.trans upper

private def step : (Nerve.ordinal 1).Hom 0 1 := ⟨(by decide : (0 : Fin 2) ≤ 1)⟩

private theorem named_old (X : Row.Obj) :
    HEq (X.val.map step).native.old opposing :=
  horizontally (X := X) step

/-- Every actual line diagram over the opposing earlier substitution
has transposing transport at its terminal vertex. -/
theorem evaluation_detects (X : Row.Obj) : detect (readLine (evaluation.obj X)) = true := by
  let a := rowRead X 0
  let b := rowRead X 1
  let oldMap := X.val.map step
  let moved := retagArrow (readLine_install a).symm (readLine_install b).symm oldMap
  exact reaches_opposite (readLine a) (readLine b) moved
    (eq_of_heq ((retagArrow_base _ _ oldMap).trans (named_old X)))

private def stationaryObject : Last.Obj := ⟨stationary, rfl⟩

private theorem stationary_detects : detect (readLine stationaryObject) = false := by
  change detect (read (P := pair) ends stationary) = false
  let Y := read (P := pair) ends stationary
  let span := spanOf Y
  let point := ((Classical.choice (span.cover false)).contractedFibres.centre).apply lowerLabel
  have hi := congrArg (fun p : Y.whole.family.total.At 0 => p.2.down)
    (SignatureNativeFixedCodeLineTransport.include_trajectory fixed Y true point)
  have lo := congrArg (fun p : Y.whole.family.total.At 0 => p.2.down)
    (SignatureNativeFixedCodeLineTransport.include_trajectory fixed Y false point)
  have same : (((span.leg true).value.apply point).2.down) = (((span.leg false).value.apply point).2.down) :=
    hi.trans lo.symm
  exact same.trans (congrArg (fun p : (labels base).family.total.At 0 => p.2.down)
    ((Classical.choice (span.cover false)).contractedFibres.sectionAt lowerLabel))

private def labelComponent : Components.Points (Simplicial.nerve Last) → Bool :=
  Quot.lift (fun point => detect (readLine (point.obj 0))) (fun _ _ edge => by
    obtain ⟨line, lower, upper⟩ := edge
    have first := congrArg (fun x : (Simplicial.nerve Last).grade 0 => x.obj 0) lower
    have next := congrArg (fun x : (Simplicial.nerve Last).grade 0 => x.obj 0) upper
    let vertical := line.map (show (Nerve.ordinal 1).Hom 0 1 from ⟨by decide⟩)
    exact (congrArg (fun obj => detect (readLine obj)) first).symm.trans
      ((detect_natural (readFibreMove vertical)).trans (congrArg (fun obj => detect (readLine obj)) next)))

/-- The strict terminal evaluation misses an entire component of
the realized target, not just one chosen line representative. -/
theorem terminal_evaluation_not_inverted :
    ¬ Nonempty (Inverse (nativeRealization.nerveFunctor.map evaluation)) := by
  rintro ⟨inverse⟩
  let v := (Simplicial.vertex (D := Last) stationaryObject).apply (n := 0) PUnit.unit
  obtain ⟨prior, agrees⟩ := Components.classes_surjective (Simplicial.nerveMap evaluation) inverse (Components.classOf v)
  induction prior using Quot.inductionOn with
  | _ original =>
    have reads := congrArg labelComponent agrees
    change detect (readLine (evaluation.obj (original.obj 0))) = detect (readLine stationaryObject) at reads
    exact Bool.noConfusion ((evaluation_detects (original.obj 0)).symm.trans (reads.trans stationary_detects))

end
end NatCubical.Glue.Sections.SignatureNativeUnmarkedTerminalEvaluationObstruction
