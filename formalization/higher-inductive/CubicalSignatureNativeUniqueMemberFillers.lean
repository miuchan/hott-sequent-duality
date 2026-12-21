import CubicalSignatureNativeRawMemberElimination

namespace NatCubical.Glue.Sections.SignatureNativeUniqueMemberFillers

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape Morphism)
open SignatureNativePrefixArityLimits (pathShape pathMorphism endpointMorphism)
open SignatureNativePrefixFillerArities (fillers argument lower reverse)
open SignatureNativePrefixFillerMotiveBaseChange (selected selected_argument selectedBox)
open SignatureNativePrefixEvaluatedFibreLifts (Cartesian)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)
open BrownMappingPaths (applyPaths)

universe u x y

noncomputable section

section Geometry

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  {S V Q : Shape P}

/-- The lower relative path projection is injective: a base line and
    its starting member determine the entire lifted line. -/
def UniqueLower (over : Morphism V Q) : Prop :=
  ∀ (X : C.Obj) {d : Nat} (first next : (V.space X).At (d+1)),
    (over.map X).apply first = (over.map X).apply next →
    (V.space X).restrict first (CubeSub.close false) = (V.space X).restrict next (CubeSub.close false) →
    first = next

theorem UniqueLower.of_degree_injective (over : Morphism V Q)
    (injective : ∀ X d, Function.Injective (@(over.map X).apply d)) : UniqueLower over :=
  fun X d _ _ base _ => injective X (d+1) base

theorem UniqueLower.cartesian {PV PQ : Shape P} {over : Morphism V Q}
    {original : Morphism PV PQ} {change : Morphism Q PQ} {read : Morphism V PV}
    (square : Cartesian over original change read) (unique : UniqueLower original) : UniqueLower over := by
  intro X d first next base cap
  apply (square.lifts X).ext base
  apply unique X
  · exact (congrArg (fun map => (map.map X).apply first) square.square).trans
      ((congrArg (change.map X).apply base).trans
        (congrArg (fun map => (map.map X).apply next) square.square).symm)
  · exact ((read.map X).natural first (CubeSub.close false)).trans
      ((congrArg (read.map X).apply cap).trans ((read.map X).natural next (CubeSub.close false)).symm)

variable (over : Morphism V Q) (cap : Morphism S V) (trace : Morphism S (pathShape Q))
  (starts : cap.thenMap over = trace.thenMap (endpointMorphism Q false))

theorem argument_injective (unique : UniqueLower over) (X : C.Obj) (d : Nat) :
    Function.Injective (@((argument over cap trace starts).map X).apply d) := by
  intro first next point
  have same : ((lower over).map X).apply first.val.2 = ((lower over).map X).apply next.val.2 :=
    first.property.trans ((congrArg ((SignatureNativePrefixFillerArities.request over cap trace starts).map X).apply
      point).trans next.property.symm)
  exact Subtype.ext (Prod.ext point (unique X _ _ (congrArg (fun p => p.val.2) same)
    (congrArg (fun p => p.val.1) same)))

/-- Componentwise right inverses of an injective arity morphism
    preserve entire model motions by uniqueness in degree d+1. -/
def sectionOfInjective {source target : Shape P} (over : Morphism target source)
    (component : ∀ X, Map (source.space X) (target.space X))
    (rightInverse : ∀ X, (component X).thenMap (over.map X) = Map.identityMap _)
    (injective : ∀ X d, Function.Injective (@(over.map X).apply d)) : Morphism source target where
  map := component
  natural {_ Y} f := Map.equal_of_apply_eq fun {d} point => by
    apply injective Y d
    exact (congrArg (fun map => map.apply ((component _).apply point)) (over.natural f)).symm.trans
      ((congrArg (source.change f).apply (congrArg (fun map => map.apply point) (rightInverse _))).trans
        (congrArg (fun map => map.apply ((source.change f).apply point)) (rightInverse Y)).symm)
  preserves {_ Y} f := Map.equal_of_apply_eq fun {d} point => by
    apply injective Y (d+1)
    exact (congrArg (fun map => map.apply ((component (P f).apex).apply point)) (over.preserves f)).symm.trans
      ((congrArg (source.motion f).apply (congrArg (fun map => map.apply point) (rightInverse (P f).apex))).trans
        (congrArg (fun map => map.apply ((source.motion f).apply point)) (rightInverse Y)).symm)

/-- The actual Kan selections form a strict section when relative lines
    with fixed lower face are unique. The proof uses no restriction on
    how the per-model Kan operations were chosen. -/
def chosenSection (kan : ∀ X, Kan Cofibrations.original (over.map X)) (unique : UniqueLower over) :
    Morphism S (fillers over cap trace starts) :=
  sectionOfInjective (argument over cap trace starts)
    (fun X => selected over cap trace starts X (kan X))
    (fun X => selected_argument over cap trace starts X (kan X))
    (argument_injective over cap trace starts unique)

/-- The actual model change between evaluated motive displays is a map
    over the corresponding change of based arguments. -/
def changeFamily (over : Morphism V Q) {X Y : C.Obj} (f : C.Hom X Y) :
    FamilyMap (over.map X) (over.map Y) (Q.change f) :=
  ⟨V.change f, fun point => (congrArg (fun map => map.apply point) (over.natural f)).symm⟩

theorem selectedBox_change {X Y : C.Obj} (f : C.Hom X Y) {d : Nat} (point : (S.space X).At d) :
    (changeFamily over f).mapBox (selectedBox over cap trace starts X point) =
      selectedBox over cap trace starts Y ((S.change f).apply point) := by
  apply Box.ext_components
  · exact congrArg (fun map => map.apply point) (trace.natural f)
  · rfl
  · exact congrArg (fun map => map.apply point) (cap.natural f)
  · intro e sub _ active
    exact (Extent.empty_elim active).elim

/-- Across one model arrow, preservation of the specified Kan operation
    supplies equality of the whole selected fillers by the original box
    comparison. This works even when relative lines are not unique. -/
theorem selected_change_of_preserves {X Y : C.Obj} (f : C.Hom X Y)
    (old : Kan Cofibrations.original (over.map X)) (next : Kan Cofibrations.original (over.map Y))
    (preserves : (changeFamily over f).Preserves old next) :
    (selected over cap trace starts X old).thenMap ((fillers over cap trace starts).change f) =
      (S.change f).thenMap (selected over cap trace starts Y next) := by
  apply Map.equal_of_apply_eq
  intro d point
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · change (V.change f).apply (old.cchmFilling.fill (selectedBox over cap trace starts X point) (Extent.empty_allowed d)) =
      next.cchmFilling.fill (selectedBox over cap trace starts Y ((S.change f).apply point)) (Extent.empty_allowed d)
    exact (FamilyMap.Preserves.filling (changeFamily over f) preserves (fun _ => ⟨.literal 0 false, rfl⟩)
      (selectedBox over cap trace starts X point) (Extent.empty_allowed d)).trans
      (next.cchmFilling.fill_equal (selectedBox_change over cap trace starts f point) _ _)

end Geometry

section Based

open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixSourceIdentity (CodeRead Endpoint)
open SignatureNativePrefixBasedMotiveSite (arity binder refl opened)
open SignatureNativePrefixInfinitaryCodeSemantics (Meaning)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureKaposiKovacsDisplayedTermIdentity (BasedRead JRead)
open SignatureNativePrefixResolvedMemberJ (MethodMotion motiveTotal over resolved selectedAt wholeFiller)
open SignatureNativePrefixResolvedMemberJCall (center RepresentedProof name)
open SignatureNativeRawMemberElimination (AtMotive Beta)
open SignatureNativePrefixNativeResolvedCall (chosen meaning motion laws nativeValue)
open SignatureNativePrefixTermExpressions (nativeObservation)
open SignatureBasedSourceReindex (universeRead)
open SignatureKaposiKovacsDisplayedPathOverChange (ambient_universal classify_decoded)

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}}
  {site : Site P.paths scope} {domain point motive method endpoint proof : RawTerm}
  (type : CodeRead host site domain) (start : Endpoint type point)

section Motive

variable (checked : BasedRead host scope (binder type start) motive method)
  (interpreted : Meaning host (opened type start) motive) (move : Motions interpreted.endpoint)
  (methodMotion : MethodMotion type start checked interpreted move)

/-- At the actual checked motive use precisely the original empty-box
    Kan choices, now strictly compatible with all model arrows. -/
def basedSection (unique : UniqueLower (over type start interpreted move)) :
    Morphism (arity type start) (resolved type start checked interpreted move methodMotion) :=
  chosenSection (over type start interpreted move) _ _ _ (fun X => (interpreted.endpoint.family X).kan) unique

theorem basedSection_reads (unique : UniqueLower (over type start interpreted move)) (X : P.models.Obj) :
    (basedSection type start checked interpreted move methodMotion unique).map X =
      selectedAt type start checked interpreted move X methodMotion := rfl

end Motive

variable (prepared : AtMotive (motive := motive) (method := method) type start)
  (call : JRead host scope (center type start).start motive method endpoint proof)
  (path : RepresentedProof type start call)

private abbrev names := prepared.names (chosen type start call)
private abbrev jMotive := meaning type start call prepared.code.index (names type start prepared call)
private abbrev jMotions := motion type start call prepared.code.index (names type start prepared call)
private abbrev jLaws := laws type start call prepared.code.index (names type start prepared call) prepared.method prepared.typed

/-- The original emitted member itself is strictly interpreted whenever
    the evaluated motive has unique whole lower lifts. -/
def j (unique : UniqueLower (over type start (jMotive type start prepared call) (jMotions type start prepared call))) :
    Morphism site.input (SignatureNativePrefixExpressions.totals P.paths) :=
  ((name type start call path).thenMap
    (basedSection type start (chosen type start call) (jMotive type start prepared call)
      (jMotions type start prepared call) (jLaws type start prepared call) unique)).thenMap
    (nativeValue type start call prepared.code.index (names type start prepared call) prepared.method prepared.typed)

theorem resultLaws
    (unique : UniqueLower (over type start (jMotive type start prepared call) (jMotions type start prepared call))) :
    SignatureNativeRawMemberElimination.Eliminate.ResultLaws type start prepared call path :=
  ⟨(j type start prepared call path unique).natural, (j type start prepared call path unique).preserves⟩

/-- Dependence of the motive on the opened proof/endpoint is harmless
    when the earlier carrier already has unique relative path lifts. -/
theorem resultLaws_of_carrier
    (unique : UniqueLower (SignatureNativePrefixExpressions.projection P.paths)) :
    SignatureNativeRawMemberElimination.Eliminate.ResultLaws type start prepared call path :=
  resultLaws type start prepared call path (UniqueLower.cartesian
    (SignatureNativePrefixNativeResolvedCall.display type start call prepared.code.index
      (names type start prepared call)).cartesian unique)

variable {type} (found : Beta (point := point) (motive := motive) (method := method) type)

/-- The actual beta line is strictly interpreted, including both axes of
    model motion. The reversal changes only the inner computation axis. -/
def beta (unique : UniqueLower (over type found.start found.interpretation found.motion)) :
    Morphism site.input (pathShape (motiveTotal type found.start found.interpretation found.motion)) :=
  (((refl type found.start).thenMap
      (basedSection type found.start found.lexical found.interpretation found.motion found.laws unique)).thenMap
      (wholeFiller type found.start found.lexical found.interpretation found.motion found.laws)).thenMap
    (reverse (motiveTotal type found.start found.interpretation found.motion))

theorem beta_reads (unique : UniqueLower (over type found.start found.interpretation found.motion))
    (X : P.models.Obj) :
    (beta found unique).map X = found.lineAt X :=
  Map.equal_of_apply_eq fun _ => rfl

def betaOfCarrier (unique : UniqueLower (SignatureNativePrefixExpressions.projection P.paths)) :
    Morphism site.input (pathShape (motiveTotal type found.start found.interpretation found.motion)) :=
  beta found (UniqueLower.cartesian found.display.cartesian unique)

theorem betaOfCarrier_reads (unique : UniqueLower (SignatureNativePrefixExpressions.projection P.paths))
    (X : P.models.Obj) :
    (betaOfCarrier found unique).map X = found.lineAt X :=
  beta_reads found _ X

/-- The whole chosen beta also gives a native path operand in the old
    carrier, with its path coordinate and exterior model motion intact. -/
def betaNative (unique : UniqueLower (over type found.start found.interpretation found.motion)) :
    Morphism site.input (pathShape (SignatureNativePrefixExpressions.totals P.paths)) :=
  (beta found unique).thenMap (pathMorphism found.display.read)

theorem betaNative_reads (unique : UniqueLower (over type found.start found.interpretation found.motion))
    (X : P.models.Obj) {d : Nat} (parameter : (site.input.space X).At d) :
    (nativeObservation (P := P) X).apply (((betaNative found unique).map X).apply parameter) =
      (universeRead found.lexical.data.code).apply (found.computation.line.value ((site.chart X).apply parameter)) := by
  let read := (SignatureNativePrefixResolvedMemberJ.readMotive type found.start found.lexical found.interpretation X).value
  have chartRead : read.thenMap (universeRead found.lexical.data.code) =
      (found.display.read.map X).thenMap (nativeObservation X) :=
    (congrArg read.thenMap (classify_decoded found.lexical.data.code).symm).trans
      ((ambient_universal found.lexical.data.family (found.interpretation.endpoint.family X)
        (SignatureNativePrefixBasedMotiveSite.chart type found.start X)
        (SignatureNativePrefixResolvedMemberJ.same_family type found.start found.lexical found.interpretation X)).trans
        (found.display.payload X).symm)
  have reads := congrArg (fun map => map.apply (found.valueAt X parameter)) chartRead.symm
  exact reads.trans (congrArg (universeRead found.lexical.data.code).apply (found.valueAt_reads X parameter))

end Based

end
end NatCubical.Glue.Sections.SignatureNativeUniqueMemberFillers
