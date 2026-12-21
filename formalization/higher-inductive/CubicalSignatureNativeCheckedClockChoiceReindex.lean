import CubicalSignatureNativePiClockReindex
import CubicalSignatureNativeClockGraphChoice
import CubicalSignatureNativeMovingRelabelClock

namespace NatCubical.Glue.Sections.SignatureNativeCheckedClockChoiceReindex

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativePiClockComparison (evaluate evaluate_pre evaluate_post clocked lowerDrop lowerDropLift argumentClock
  GraphArguments SignedChoiceAgreement signedRequest)
open SignatureNativeCodeLinePullbacks (Cylinder)
open SignatureNativeCodeLineGeometry (cylinderMap)
open SignatureKaposiKovacsDisplayedUniverse (liftMap)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers)
open DependentProduct (ArgumentSection matchingArgument)

universe u x y
noncomputable section
set_option maxHeartbeats 1500000

section RelativeSquare

variable {A D K T U V P Q : Context.{u}}
  {localSource : Map U A} {oldSource : Map V D} {localTarget : Map P K} {oldTarget : Map Q T}
  {localBase : Map A K} {oldBase : Map D T} {sourceBase : Map A D} {targetBase : Map K T}
  (here : FamilyMap localSource localTarget localBase) (old : FamilyMap oldSource oldTarget oldBase)
  (source : FamilyMap localSource oldSource sourceBase) (target : FamilyMap localTarget oldTarget targetBase)
  (baseSquare : localBase.thenMap targetBase = sourceBase.thenMap oldBase)
  (valueSquare : here.value.thenMap target.value = source.value.thenMap old.value)

abbrev localRequests := localTarget.pullback localBase
abbrev oldRequests := oldTarget.pullback oldBase

/-- Transport a relative request using both strictly commuting base
    maps and the originally named target value. -/
def requests : Map (localRequests (localBase := localBase) (localTarget := localTarget))
    (oldRequests (oldBase := oldBase) (oldTarget := oldTarget)) where
  apply point := ⟨(sourceBase.apply point.val.1, target.value.apply point.val.2),
    (target.over point.val.2).trans ((congrArg targetBase.apply point.property).trans
      (congrArg (fun map => map.apply point.val.1) baseSquare))⟩
  natural point sub := Subtype.ext (Prod.ext (sourceBase.natural point.val.1 sub) (target.value.natural point.val.2 sub))

/-- The actual map between the whole relative matching problems. -/
def matchingSquare :
    FamilyMap (matchingArgument here) (matchingArgument old) (requests target baseSquare) where
  value := source.value
  over point := Subtype.ext (Prod.ext (source.over point)
    (congrArg (fun map => map.apply point) valueSquare).symm)

variable (sourceLift : source.Lift) (targetLift : target.Lift)

/-- Both boundary inclusions being Cartesian makes the relative request
    square Cartesian, even when the ambient comparison has many lifts. -/
def matchingLift : (matchingSquare here old source target baseSquare valueSquare).Lift where
  lift request oldValue fits := sourceLift.lift request.val.1 oldValue (congrArg (fun value => value.val.1) fits)
  lift_parameter request oldValue fits := by
    let sourceFit := congrArg (fun value => value.val.1) fits
    let chosen := sourceLift.lift request.val.1 oldValue sourceFit
    have atBase := sourceLift.lift_parameter request.val.1 oldValue sourceFit
    refine Subtype.ext (Prod.ext atBase ?_)
    apply targetLift.ext
    · exact (here.over chosen).trans ((congrArg localBase.apply atBase).trans request.property.symm)
    · exact (congrArg (fun map => map.apply chosen) valueSquare).trans
        ((congrArg old.value.apply (sourceLift.lift_value request.val.1 oldValue sourceFit)).trans
          (congrArg (fun value => value.val.2) fits))
  lift_value request oldValue fits := sourceLift.lift_value request.val.1 oldValue (congrArg (fun value => value.val.1) fits)
  ext equalBase equalValue := sourceLift.ext (congrArg (fun request => request.val.1) equalBase) equalValue

private def uniformOfMatchingLift {S T A B : Context.{u}} {p : Map S A} {q : Map T B} {change : Map A B}
    (move : FamilyMap p q change) (lift : move.Lift) {cof : Cofibrations} (fill : UniformFillers (over := q) cof) :
    UniformFillers (over := p) cof := by
  let chart : Map S (q.pullback change) :=
    ⟨fun point => ⟨(p.apply point, move.value.apply point), move.over point⟩,
      fun point sub => Subtype.ext (Prod.ext (p.natural point sub) (move.value.natural point sub))⟩
  let read := liftMap lift (q.pullbackProjection change) (q.pullbackForget change) (fun point => point.property)
  exact UniformFillers.retract (larger := q.pullbackProjection change) {
    intoDomain := chart
    backDomain := read
    intoBase := Map.identityMap A
    backBase := Map.identityMap A
    intoSquare _ := rfl
    backSquare point := lift.lift_parameter point.val.1 point.val.2 point.property
    domainCancel point := lift.ext (lift.lift_parameter _ _ (move.over point)) (lift.lift_value _ _ (move.over point))
    baseCancel _ := rfl } (fill.pullback change)

/-- Original matching uniformity pulls back under two Cartesian
    comparisons, on any admitted class of extents. -/
def reindexUniform {cof : Cofibrations} (fill : UniformFillers (over := matchingArgument old) cof) :
    UniformFillers (over := matchingArgument here) cof :=
  uniformOfMatchingLift (matchingSquare here old source target baseSquare valueSquare)
    (matchingLift here old source target baseSquare valueSquare sourceLift targetLift) fill

variable (ambient : ArgumentSection old)

private theorem chosenFits {d : Nat} (request : (localRequests (localBase := localBase) (localTarget := localTarget)).At d) :
    (matchingArgument old).apply (ambient.choose.apply ((requests target baseSquare).apply request)) =
      (requests target baseSquare).apply request :=
  congrArg (fun map => map.apply ((requests target baseSquare).apply request)) ambient.reads

/-- Transport the actual chosen matching values, using the unique
    Cartesian read of the ambient value at each original local request. -/
def reindexChoice : ArgumentSection here where
  choose := liftMap (matchingLift here old source target baseSquare valueSquare sourceLift targetLift)
    (Map.identityMap _) ((requests target baseSquare).thenMap ambient.choose) (chosenFits old target baseSquare ambient)
  reads := Map.equal_of_apply_eq fun point =>
    (matchingLift here old source target baseSquare valueSquare sourceLift targetLift).lift_parameter point _
      (chosenFits old target baseSquare ambient point)

theorem reindexChoice_reads :
    (reindexChoice here old source target baseSquare valueSquare sourceLift targetLift ambient).choose.thenMap source.value =
      (requests target baseSquare).thenMap ambient.choose :=
  Map.equal_of_apply_eq fun point =>
    (matchingLift here old source target baseSquare valueSquare sourceLift targetLift).lift_value point _
      (chosenFits old target baseSquare ambient point)

end RelativeSquare

section ClockFamily

open SignatureNativePiClockReindex (cartesianFourth)

variable {A D : Context.{u}} {here : Fibrant.{u+1,u} A} {old : Fibrant.{u+1,u} D}
  {change : Map A D} (comparison : FamilyMap here.family.projection old.family.projection change)

private theorem clockFits {d : Nat} (point : (clocked here).family.total.At d) :
    old.family.projection.apply (comparison.value.apply ((lowerDrop here).value.apply point)) =
      ((cylinderMap change).apply point.1).1 :=
  comparison.over ((lowerDrop here).value.apply point)

private def clockFamily : FamilyMap (clocked here).family.projection (clocked old).family.projection (cylinderMap change) where
  value := liftMap (lowerDropLift old) ((clocked here).family.projection.thenMap (cylinderMap change))
    ((lowerDrop here).value.thenMap comparison.value) (clockFits comparison)
  over point := (lowerDropLift old).lift_parameter _ _ (clockFits comparison point)

private theorem clockFamily_lower :
    (clockFamily comparison).value.thenMap (lowerDrop old).value = (lowerDrop here).value.thenMap comparison.value :=
  Map.equal_of_apply_eq fun point => (lowerDropLift old).lift_value _ _ (clockFits comparison point)

private def clockFamilyLift (cartesian : comparison.Lift) : (clockFamily comparison).Lift :=
  cartesianFourth (lowerDrop here) comparison (lowerDrop old) (clockFamily comparison)
    (Map.equal_of_apply_eq fun _ => rfl) (clockFamily_lower comparison).symm (lowerDropLift here) cartesian (lowerDropLift old)

private theorem clockFamily_coordinates :
    (clockFamily comparison).value.thenMap (argumentClock old) = (argumentClock here).thenMap (cylinderMap comparison.value) :=
  Map.equal_of_apply_eq fun point => Prod.ext (congrArg (fun map => map.apply point) (clockFamily_lower comparison))
    (congrArg (fun p : (Cylinder D).At _ => p.2) ((clockFamily comparison).over point))

end ClockFamily

section EvaluatedArity

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape Morphism)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixCodeLineEndpointSubstitution (reindex includeFamily change_reads)
open SignatureNativePrefixEndpointMotionSubstitution (reindexMotions reindexMotions_reads)
open SignatureNativePiClockReindex (originalClock localClock)
open SignatureNativeThinIndexClockSections (signedBase signedMap signed_base_read)
open PrincipalMatching (SortCategory)
open RoofLocalization (Functor)

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  {A D : Shape P} (entry : Endpoint D) (motion : Motions entry) (site : Morphism A D)
  {X Y : C.Obj} (f : C.Hom X Y)

private abbrev localEndpoint := reindex entry site
private abbrev localMotion := reindexMotions entry site motion
private abbrev retain (X : C.Obj) := includeFamily entry site X
private abbrev retainLift (X : C.Obj) := (entry.family X).family.reindexLift (site.map X)
private abbrev retainClock := clockFamily (here := (localEndpoint entry site).family (P f).apex)
  (old := entry.family (P f).apex) (retain entry site (P f).apex)
private abbrev retainClockLift := clockFamilyLift (here := (localEndpoint entry site).family (P f).apex)
  (old := entry.family (P f).apex) (retain entry site (P f).apex) (retainLift entry site (P f).apex)

private theorem clockBase :
    (evaluate (A.motion f)).thenMap (site.map Y) =
      (cylinderMap (site.map (P f).apex)).thenMap (evaluate (D.motion f)) :=
  (evaluate_post (A.motion f) (site.map Y)).symm.trans
    ((congrArg evaluate (site.preserves f).symm).trans (evaluate_pre (site.map (P f).apex) (D.motion f)))

private theorem clockValue :
    (localClock entry motion site f).value.thenMap (retain entry site Y).value =
      (retainClock entry site f).value.thenMap (originalClock entry motion f).value := by
  let ambient := entry.family (P f).apex
  let here := (localEndpoint entry site).family (P f).apex
  let source := (retain entry site (P f).apex).value
  let target := (retain entry site Y).value
  let read := (localMotion entry motion site).value f
  have evaluated : (evaluate read).thenMap target = (cylinderMap source).thenMap (evaluate (motion.value f)) :=
    (evaluate_post read target).symm.trans
      ((congrArg evaluate (reindexMotions_reads entry site motion f)).trans (evaluate_pre source (motion.value f)))
  change (argumentClock here).thenMap ((evaluate read).thenMap target) =
    ((retainClock entry site f).value.thenMap (argumentClock ambient)).thenMap (evaluate (motion.value f))
  exact (congrArg (argumentClock here).thenMap evaluated).trans
    (congrArg (fun map => map.thenMap (evaluate (motion.value f)))
      (clockFamily_coordinates (here := (localEndpoint entry site).family (P f).apex)
      (old := entry.family (P f).apex) (retain entry site (P f).apex))).symm

/-- Every ambient originally uniform ordinary matching remains uniform
    on the actual evaluated argument display. -/
def reindexedOrdinaryUniform {cof : Cofibrations}
    (fill : UniformFillers (over := matchingArgument (entry.change f)) cof) :
    UniformFillers (over := matchingArgument ((localEndpoint entry site).change f)) cof :=
  reindexUniform ((localEndpoint entry site).change f) (entry.change f) (retain entry site X) (retain entry site Y)
    (site.natural f).symm (change_reads entry site f) (retainLift entry site X) (retainLift entry site Y) fill

/-- Ambient clock uniformity pulls back to the original whole motion at
    the evaluated arity. No uniqueness of ambient clock lifts is used. -/
def reindexedClockUniform {cof : Cofibrations}
    (fill : UniformFillers (over := matchingArgument (originalClock entry motion f)) cof) :
    UniformFillers (over := matchingArgument (localClock entry motion site f)) cof :=
  reindexUniform (localClock entry motion site f) (originalClock entry motion f)
    (retainClock entry site f) (retain entry site Y) (clockBase site f) (clockValue entry motion site f)
    (retainClockLift entry site f) (retainLift entry site Y) fill

def reindexedOrdinary (ambient : ArgumentSection (entry.change f)) :
    ArgumentSection ((localEndpoint entry site).change f) :=
  reindexChoice ((localEndpoint entry site).change f) (entry.change f) (retain entry site X) (retain entry site Y)
    (site.natural f).symm (change_reads entry site f) (retainLift entry site X) (retainLift entry site Y) ambient

theorem reindexedOrdinary_reads (ambient : ArgumentSection (entry.change f)) :
    (reindexedOrdinary entry site f ambient).choose.thenMap (retain entry site X).value =
      (requests (retain entry site Y) (site.natural f).symm).thenMap ambient.choose :=
  reindexChoice_reads ((localEndpoint entry site).change f) (entry.change f) (retain entry site X) (retain entry site Y)
    (site.natural f).symm (change_reads entry site f) (retainLift entry site X) (retainLift entry site Y) ambient

def reindexedClockChoice (ambient : ArgumentSection (originalClock entry motion f)) :
    ArgumentSection (localClock entry motion site f) :=
  reindexChoice (localClock entry motion site f) (originalClock entry motion f) (retainClock entry site f) (retain entry site Y)
    (clockBase site f) (clockValue entry motion site f) (retainClockLift entry site f) (retainLift entry site Y) ambient

theorem reindexedClockChoice_reads (ambient : ArgumentSection (originalClock entry motion f)) :
    (reindexedClockChoice entry motion site f ambient).choose.thenMap (retainClock entry site f).value =
      (requests (retain entry site Y) (clockBase site f)).thenMap ambient.choose :=
  reindexChoice_reads (localClock entry motion site f) (originalClock entry motion f)
    (retainClock entry site f) (retain entry site Y) (clockBase site f) (clockValue entry motion site f)
    (retainClockLift entry site f) (retainLift entry site Y) ambient

private abbrev ordinaryRequests := requests (retain entry site Y) (site.natural f).symm
private abbrev clockRequests := requests (retain entry site Y) (clockBase site f)
private abbrev hereGraph := (localEndpoint entry site).change (P f).graph
private abbrev thereGraph := entry.change (P f).graph

/-- The actual native stationary graph is preserved by the transported
    full clock section and the corresponding transported ordinary choice. -/
theorem reindexedGraph (ordinary : ArgumentSection (entry.change f))
    (ambient : ArgumentSection (originalClock entry motion f))
    (graph : GraphArguments (D.motion f) (motion.value f) (motion.projects f) (thereGraph entry f)
      (entry.change f) ambient ordinary) :
    GraphArguments (A.motion f) ((localMotion entry motion site).value f) ((localMotion entry motion site).projects f)
      (hereGraph entry site f) ((localEndpoint entry site).change f)
      (reindexedClockChoice entry motion site f ambient) (reindexedOrdinary entry site f ordinary) := by
  intro d parameter argument clockFits endFits
  let point : (((localEndpoint entry site).family Y).family.projection.pullback (A.change f)).At d :=
    ⟨(parameter.1, argument), endFits⟩
  let clockPoint : (((localEndpoint entry site).family Y).family.projection.pullback (evaluate (A.motion f))).At d :=
    ⟨((cylinderMap (A.change (P f).graph)).apply parameter, argument), clockFits⟩
  let indexed := (ordinaryRequests entry site f).apply point
  let clockedIndex := (clockRequests entry site f).apply clockPoint
  let originalParameter := ((site.map X).apply parameter.1, parameter.2)
  have chart : clockedIndex.val.1 = (cylinderMap (D.change (P f).graph)).apply originalParameter :=
    Prod.ext (congrArg (fun map => map.apply parameter.1) (site.natural (P f).graph)).symm rfl
  have oldFits : (entry.family Y).family.projection.apply indexed.val.2 =
      (evaluate (D.motion f)).apply ((cylinderMap (D.change (P f).graph)).apply originalParameter) :=
    clockedIndex.property.trans (congrArg (evaluate (D.motion f)).apply chart)
  have oldNamed : clockedIndex =
      ⟨((cylinderMap (D.change (P f).graph)).apply originalParameter, indexed.val.2), oldFits⟩ :=
    Subtype.ext (Prod.ext chart rfl)
  have oldRead : (lowerDrop (entry.family (P f).apex)).value.apply (ambient.choose.apply clockedIndex) =
      (thereGraph entry f).value.apply (ordinary.choose.apply indexed) :=
    (congrArg (fun req => (lowerDrop (entry.family (P f).apex)).value.apply (ambient.choose.apply req)) oldNamed).trans
      (graph originalParameter indexed.val.2 oldFits indexed.property)
  let chosen := reindexedClockChoice entry motion site f ambient
  let oldChoice := reindexedOrdinary entry site f ordinary
  let above := chosen.choose.apply clockPoint
  let member := oldChoice.choose.apply point
  let here := (localEndpoint entry site).family (P f).apex
  let dropped := (lowerDrop here).value.apply above
  let drawn := (hereGraph entry site f).value.apply member
  have dropOver : here.family.projection.apply dropped = (A.change (P f).graph).apply parameter.1 :=
    ((lowerDrop here).over above).trans (congrArg (fun value : (Cylinder (A.space (P f).apex)).At d => value.1)
      (chosen.parameter clockPoint))
  have drawOver : here.family.projection.apply drawn = (A.change (P f).graph).apply parameter.1 :=
    ((hereGraph entry site f).over member).trans (congrArg (A.change (P f).graph).apply (oldChoice.parameter point))
  have dropRead : (retain entry site (P f).apex).value.apply dropped =
      (lowerDrop (entry.family (P f).apex)).value.apply (ambient.choose.apply clockedIndex) :=
    (congrArg (fun map => map.apply above)
      (clockFamily_lower (here := here) (old := entry.family (P f).apex) (retain entry site (P f).apex))).symm.trans
      (congrArg (lowerDrop (entry.family (P f).apex)).value.apply
        (congrArg (fun map => map.apply clockPoint) (reindexedClockChoice_reads entry motion site f ambient)))
  have drawRead : (retain entry site (P f).apex).value.apply drawn =
      (thereGraph entry f).value.apply (ordinary.choose.apply indexed) :=
    (congrArg (fun map => map.apply member) (change_reads entry site (P f).graph)).trans
      (congrArg (thereGraph entry f).value.apply
        (congrArg (fun map => map.apply point) (reindexedOrdinary_reads entry site f ordinary)))
  exact (retainLift entry site (P f).apex).ext (dropOver.trans drawOver.symm) (dropRead.trans (oldRead.trans drawRead.symm))

private abbrev hereSigned := signedMap (localEndpoint entry site) f
private abbrev thereSigned := signedMap entry f

private theorem signedBaseSquare (side : Bool) :
    (signedBase (S := A) f side).thenMap (site.map Y) =
      (site.map (P f).apex).thenMap (signedBase (S := D) f side) := by
  cases side
  · exact (congrArg (A.change (P f).left).thenMap (site.natural f).symm).trans
      (congrArg (fun map => map.thenMap (D.change f)) (site.natural (P f).left).symm)
  · exact (site.natural (P f).right).symm

private theorem signedValueSquare (side : Bool) :
    (hereSigned entry site f side).value.thenMap (retain entry site Y).value =
      (retain entry site (P f).apex).value.thenMap (thereSigned entry f side).value := by
  cases side
  · exact (congrArg ((localEndpoint entry site).change (P f).left).value.thenMap (change_reads entry site f)).trans
      (congrArg (fun map => map.thenMap (entry.change f).value) (change_reads entry site (P f).left))
  · exact change_reads entry site (P f).right

private abbrev signedRequests (side : Bool) := requests (retain entry site Y) (signedBaseSquare site f side)

/-- Lift the actual originally prescribed signed choice, at the evaluated
    lower or upper native endpoint and unchanged argument request. -/
def reindexedSigned (side : Bool) (ambient : ArgumentSection (thereSigned entry f side)) :
    ArgumentSection (hereSigned entry site f side) :=
  reindexChoice (hereSigned entry site f side) (thereSigned entry f side) (retain entry site (P f).apex)
    (retain entry site Y) (signedBaseSquare site f side) (signedValueSquare entry site f side)
    (retainLift entry site (P f).apex) (retainLift entry site Y) ambient

theorem reindexedSigned_reads (side : Bool) (ambient : ArgumentSection (thereSigned entry f side)) :
    (reindexedSigned entry site f side ambient).choose.thenMap (retain entry site (P f).apex).value =
      (signedRequests entry site f side).thenMap ambient.choose :=
  reindexChoice_reads (hereSigned entry site f side) (thereSigned entry f side) (retain entry site (P f).apex)
    (retain entry site Y) (signedBaseSquare site f side) (signedValueSquare entry site f side)
    (retainLift entry site (P f).apex) (retainLift entry site Y) ambient

/-- Each independently chosen ambient signed comparison is preserved
    by the transported clock choice and its reindexed signed choice. -/
theorem reindexedSignedAgreement (ambientClock : ArgumentSection (originalClock entry motion f))
    (side : Bool) (ambientSigned : ArgumentSection (thereSigned entry f side))
    (agreement : SignedChoiceAgreement (D.motion f) (motion.value f) (motion.projects f) side
      (thereSigned entry f side) (signed_base_read (S := D) f side) ambientClock ambientSigned) :
    SignedChoiceAgreement (A.motion f) ((localMotion entry motion site).value f) ((localMotion entry motion site).projects f)
      side (hereSigned entry site f side) (signed_base_read (S := A) f side)
      (reindexedClockChoice entry motion site f ambientClock) (reindexedSigned entry site f side ambientSigned) := by
  intro d parameter argument fits
  let input : (((localEndpoint entry site).family Y).family.projection.pullback (signedBase (S := A) f side)).At d :=
    ⟨(parameter, argument), fits⟩
  let clockInput := signedRequest (A.motion f) side (signed_base_read (S := A) f side) parameter argument fits
  let named := (signedRequests entry site f side).apply input
  let clockNamed := (clockRequests entry site f).apply clockInput
  have actual : clockNamed =
      signedRequest (D.motion f) side (signed_base_read (S := D) f side) named.val.1 named.val.2 named.property :=
    Subtype.ext rfl
  let chosen := reindexedClockChoice entry motion site f ambientClock
  let chosenSign := reindexedSigned entry site f side ambientSigned
  let above := chosen.choose.apply clockInput
  let here := (localEndpoint entry site).family (P f).apex
  let dropped := (lowerDrop here).value.apply above
  let signedValue := chosenSign.choose.apply input
  have droppedOver : here.family.projection.apply dropped = parameter :=
    ((lowerDrop here).over above).trans
      (congrArg (fun value : (Cylinder (A.space (P f).apex)).At d => value.1) (chosen.parameter clockInput))
  have oldRead : (lowerDrop (entry.family (P f).apex)).value.apply (ambientClock.choose.apply clockNamed) =
      ambientSigned.choose.apply named :=
    (congrArg (fun req => (lowerDrop (entry.family (P f).apex)).value.apply (ambientClock.choose.apply req)) actual).trans
      (agreement named.val.1 named.val.2 named.property)
  have droppedRead : (retain entry site (P f).apex).value.apply dropped =
      (lowerDrop (entry.family (P f).apex)).value.apply (ambientClock.choose.apply clockNamed) :=
    (congrArg (fun map => map.apply above)
      (clockFamily_lower (here := here) (old := entry.family (P f).apex) (retain entry site (P f).apex))).symm.trans
      (congrArg (lowerDrop (entry.family (P f).apex)).value.apply
        (congrArg (fun map => map.apply clockInput) (reindexedClockChoice_reads entry motion site f ambientClock)))
  have signedRead : (retain entry site (P f).apex).value.apply signedValue = ambientSigned.choose.apply named :=
    congrArg (fun map => map.apply input) (reindexedSigned_reads entry site f side ambientSigned)
  exact (retainLift entry site (P f).apex).ext (droppedOver.trans (chosenSign.parameter input).symm)
    (droppedRead.trans (oldRead.trans signedRead.symm))

end EvaluatedArity

section CheckedPositive

open SignatureNativePiClockReindex (originalClock localClock)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixDisplayPresentation (native)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixSourceIdentity (CodeRead)

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}}
  {site : Site P.paths scope} {domain : SignatureKaposiKovacsSyntax.RawTerm} (selected : CodeRead host site domain)
  {X Y : P.models.Obj} (f : P.models.Hom X Y)

private abbrev carrierDisplay := native P.paths

/-- The checked positive argument's own display inherits original
    ordinary matching fills from the actual ambient carrier map. -/
def checkedOrdinaryUniform {cof : Cofibrations}
    (fill : UniformFillers (over := matchingArgument ((carrierDisplay (P := P)).endpoint.change f)) cof) :
    UniformFillers (over := matchingArgument ((SignatureNativeCheckedPositivePi.lower selected).change f)) cof :=
  reindexedOrdinaryUniform (carrierDisplay (P := P)).endpoint selected.index f fill

abbrev checkedClock :=
  localClock (carrierDisplay (P := P)).endpoint (carrierDisplay (P := P)).motions selected.index f

/-- Uniform clock matching on the actual checked positive binder, obtained
    by pulling back the full earlier carrier clock. -/
def checkedClockUniform {cof : Cofibrations}
    (fill : UniformFillers (over := matchingArgument (originalClock (carrierDisplay (P := P)).endpoint
      (carrierDisplay (P := P)).motions f)) cof) :
    UniformFillers (over := matchingArgument (checkedClock selected f)) cof :=
  reindexedClockUniform (carrierDisplay (P := P)).endpoint (carrierDisplay (P := P)).motions selected.index f fill

end CheckedPositive

section DependentRelabel

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape Morphism indices)
open SignatureNativePrefixDisplayPresentation (native)
open SignatureNativePrefixCodeLineEndpointSubstitution (change_reads)
open SignatureNativePiClockReindex (localClock)
open SignatureNativeVertexExtentFilling (family)
open SignatureNativeDependentSortDisplays (sigmaIso)

variable {B : Context.{0}} {I J : Fibrant.{1,0} B}
  (move : FamilyMap I.family.projection J.family.projection (Map.identityMap B)) {L M : Type} (relabel : L → M)
  {S : Shape (Prefix.native B).paths} (site : Morphism S (indices (Prefix.native B).paths))

private abbrev prefixModel := Prefix.native B
private abbrev display := native (prefixModel (B := B)).paths
private abbrev source := SignatureNativeRelabelClock.model I L
private abbrev target := SignatureNativeRelabelClock.model J M
private abbrev relabelArrow := SignatureNativeMovingRelabelClock.arrow move relabel
private abbrev chosenFamily := localEndpoint (display (B := B)).endpoint site
private abbrev lower := (chosenFamily site).change (relabelArrow move relabel)
private abbrev oldTarget := (display (B := B)).family (target (M := M) (J := J))
private abbrev freshTarget := (chosenFamily site).family (target (M := M) (J := J))

private def readLabel (indexFamily : Fibrant.{1,0} B) (Label : Type) :
    Map ((display (B := B)).family (SignatureNativeRelabelClock.model indexFamily Label)).family.total
      (family indexFamily.family.total Label).family.total :=
  ((display (B := B)).read (SignatureNativeRelabelClock.model indexFamily Label)).forward.thenMap
    (sigmaIso indexFamily (family indexFamily.family.total Label)).backward

private def namedLabel (parameter : (S.space (target (M := M) (J := J))).At 0) (label : M) :
    (oldTarget (M := M) (J := J)).family.total.At 0 :=
  ((display (B := B)).read (target (M := M) (J := J))).backward.apply
    ((sigmaIso J (family J.family.total M)).forward.apply
      ⟨(site.map (target (M := M) (J := J))).apply parameter, fun _ => label⟩)

private theorem namedLabel_fits (parameter : (S.space (target (M := M) (J := J))).At 0) (label : M) :
    (oldTarget (M := M) (J := J)).family.projection.apply (namedLabel site parameter label) =
      (site.map (target (M := M) (J := J))).apply parameter :=
  congrArg (fun map => map.apply ((sigmaIso J (family J.family.total M)).forward.apply
      ⟨(site.map (target (M := M) (J := J))).apply parameter, fun _ => label⟩))
    ((display (B := B)).backward_over (target (M := M) (J := J)))

private def localLabel (parameter : (S.space (target (M := M) (J := J))).At 0) (label : M) :
    (freshTarget (J := J) (M := M) site).family.total.At 0 :=
  (retainLift (display (B := B)).endpoint site (target (M := M) (J := J))).lift parameter
    (namedLabel site parameter label) (namedLabel_fits site parameter label)

private abbrev localRequest :=
  (freshTarget (M := M) site).family.projection.pullback (S.change (relabelArrow move relabel))

private def labelRequest (parameter : (S.space (source (L := L) (I := I))).At 0) (label : M) :
    (localRequest move relabel site).At 0 :=
  let next := (S.change (relabelArrow move relabel)).apply parameter
  ⟨(parameter, localLabel site next label),
    (retainLift (display (B := B)).endpoint site (target (M := M) (J := J))).lift_parameter next
      (namedLabel site next label) (namedLabel_fits site next label)⟩

/-- Recover the label preimage from the actual local ordinary request at
    a single evaluated source vertex. -/
def localLabelSection (parameter : (S.space (source (L := L) (I := I))).At 0)
    (ordinary : ArgumentSection (lower move relabel site)) : M → L :=
  fun label => ((readLabel I L).apply
    ((retain (display (B := B)).endpoint site (source (L := L) (I := I))).value.apply
      (ordinary.choose.apply (labelRequest move relabel site parameter label)))).2 Fin.elim0

theorem localLabelSection_reads (parameter : (S.space (source (L := L) (I := I))).At 0)
    (ordinary : ArgumentSection (lower move relabel site)) (label : M) :
    relabel (localLabelSection move relabel site parameter ordinary label) = label := by
  let next := (S.change (relabelArrow move relabel)).apply parameter
  let request := labelRequest move relabel site parameter label
  let oldReader := (display (B := B)).read (target (M := M) (J := J))
  let sourceValue := (retain (display (B := B)).endpoint site (source (L := L) (I := I))).value.apply (ordinary.choose.apply request)
  let targetInclude := (retain (display (B := B)).endpoint site (target (M := M) (J := J))).value
  let raw := (relabelArrow move relabel).total.value.apply (((display (B := B)).read (source (L := L) (I := I))).forward.apply sourceValue)
  have payload :
      ((readLabel J M).apply (((display (B := B)).endpoint.change (relabelArrow move relabel)).value.apply sourceValue)).2 Fin.elim0 =
        relabel (((readLabel I L).apply sourceValue).2 Fin.elim0) :=
    (congrArg (fun point => ((sigmaIso J (family J.family.total M)).backward.apply point).2 Fin.elim0)
      (oldReader.forward_backward raw)).trans rfl
  have transport : ((display (B := B)).endpoint.change (relabelArrow move relabel)).value.apply sourceValue =
      targetInclude.apply (localLabel site next label) :=
    (congrArg (fun map => map.apply (ordinary.choose.apply request))
      (change_reads (display (B := B)).endpoint site (relabelArrow move relabel))).symm.trans
        (congrArg targetInclude.apply (ordinary.argument request))
  have namedRead : (readLabel J M).apply (namedLabel site next label) =
      ⟨(site.map (target (M := M) (J := J))).apply next, fun _ => label⟩ :=
    (congrArg (sigmaIso J (family J.family.total M)).backward.apply (oldReader.forward_backward _)).trans
      ((sigmaIso J (family J.family.total M)).backward_forward _)
  exact payload.symm.trans ((congrArg (fun value => ((readLabel J M).apply value).2 Fin.elim0) transport).trans
    ((congrArg (fun value => ((readLabel J M).apply value).2 Fin.elim0)
      ((retainLift (display (B := B)).endpoint site (target (M := M) (J := J))).lift_value next
        (namedLabel site next label) (namedLabel_fits site next label))).trans
      (congrArg (fun value => value.2 Fin.elim0) namedRead)))

/-- On any evaluated arity of the actual moving relabelling, its local
    ordinary matching choice suffices for uniform clock matching. -/
def dependentRelabelUniform (ordinary : ArgumentSection (lower move relabel site)) (cof : Cofibrations) :
    UniformFillers (over := matchingArgument (localClock (display (B := B)).endpoint
      (display (B := B)).motions site (relabelArrow move relabel))) cof := by
  classical
  by_cases inhabited : Nonempty ((S.space (source (L := L) (I := I))).At 0)
  · let point := Classical.choice inhabited
    exact reindexedClockUniform (display (B := B)).endpoint (display (B := B)).motions site (relabelArrow move relabel)
      (SignatureNativeMovingRelabelClock.clockUniform move relabel (localLabelSection move relabel site point ordinary)
        (localLabelSection_reads move relabel site point ordinary) cof)
  · let requests := (freshTarget (M := M) site).family.projection.pullback (evaluate (S.motion (relabelArrow move relabel)))
    have impossible {d : Nat} (point : requests.At d) : False :=
      let cap := (S.change ((prefixModel (B := B)).paths (relabelArrow move relabel)).left).apply point.val.1.1
      inhabited ⟨(S.space (source (L := L) (I := I))).restrict cap (fun _ => .bottom)⟩
    refine { lifts := ?_, natural := ?_ }
    · intro d extent allowed point boundary over
      exact (impossible point).elim
    · intro d e extent allowed point boundary over change restricted
      exact (impossible point).elim

open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixSourceIdentity (CodeRead)

variable {host : Host.{0}} {scope : Scope.{0}} {lexical : Site (Prefix.native B).paths scope}
  {domain : SignatureKaposiKovacsSyntax.RawTerm} (selected : CodeRead host lexical domain)

/-- A supplied ordinary section on the actual checked positive argument
    is enough for full local clock uniformity in the moving indexed
    label family. Its ambient ordinary matching need not have a section. -/
def checkedDependentRelabelUniform
    (ordinary : ArgumentSection ((SignatureNativeCheckedPositivePi.lower selected).change (relabelArrow move relabel)))
    (cof : Cofibrations) : UniformFillers (over := matchingArgument (checkedClock selected (relabelArrow move relabel))) cof :=
  dependentRelabelUniform move relabel selected.index ordinary cof

end DependentRelabel

end
end NatCubical.Glue.Sections.SignatureNativeCheckedClockChoiceReindex
