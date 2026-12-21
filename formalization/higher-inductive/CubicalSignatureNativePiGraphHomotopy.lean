import CubicalSignatureNativeCompactPiPathAssembly

namespace NatCubical.Glue.Sections.SignatureNativePiGraphHomotopy

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeCodeLinePullbacks (Cylinder endpointMap)
open SignatureNativeCodeLineGeometry (cylinderMap)
open SignatureNativePiClockComparison (evaluate evaluate_pre evaluate_post evaluate_signed
  GraphArguments clocked clockedBody clockLower clockBody lowerDrop bodyDrop nameSection nameSection_parameter
  nameSection_probe cylinderWithSection productMotionWithSection)
open SignatureNativeCompactPiPathAssembly (Arguments argument drop atArgument readPath readPath_end readPath_pre
  readPath_post readPath_constant evaluate_constant evaluate_moved assemble assemble_endpoint assemble_projects)
open DependentProduct (ArgumentSection compactMapWithSection)
open SmallDisplayedProducts (fibrant encodeMap)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownMappingPaths (paths endpoint applyPaths constant)

universe u

noncomputable section
set_option maxHeartbeats 2000000

variable {R A D Q : Context.{u}} {W : Fibrant.{u+1,u} R} {U : Fibrant.{u+1,u} A} {V : Fibrant.{u+1,u} D}
  {Z : Fibrant.{u+1,u} W.family.total} {X : Fibrant.{u+1,u} U.family.total} {Y : Fibrant.{u+1,u} V.family.total}
  {drawBase : Map R A} (drawLower : FamilyMap W.family.projection U.family.projection drawBase)
  (drawBody : FamilyMap Z.family.projection X.family.projection drawLower.value)
  (original : Map Q (fibrant W Z).family.total) (drawn : Map Q (fibrant U X).family.total)
  (drawnOver : drawn.thenMap (fibrant U X).family.projection =
    (original.thenMap (fibrant W Z).family.projection).thenMap drawBase)

abbrev originalBase (original : Map Q (fibrant W Z).family.total) := original.thenMap (fibrant W Z).family.projection

abbrev GraphInput := Arguments (V := W) (originalBase original)
private abbrev drawnBase := (originalBase original).thenMap drawBase

def graphArgument : Map (GraphInput original) (Arguments (V := U) (drawnBase (drawBase := drawBase) original)) where
  apply point := ⟨(point.val.1, drawLower.value.apply point.val.2),
    (drawLower.over point.val.2).trans (congrArg drawBase.apply point.property)⟩
  natural point sub := Subtype.ext (Prod.ext rfl (drawLower.value.natural point.val.2 sub))

def drawnArgument : Map (GraphInput original) U.family.total :=
  (argument (V := W) (originalBase original)).thenMap drawLower.value

def oldValue : Map (GraphInput original) X.family.total :=
  (atArgument (originalBase original) original rfl).thenMap drawBody.value

def drawnValue : Map (GraphInput original) X.family.total :=
  (graphArgument drawLower original).thenMap (atArgument (drawnBase original) drawn drawnOver)

/-- The assigned path compares the prescribed body with the drawn compact
    function on every graph argument, in the exact same dependent fibre. -/
structure GraphPaths where
  whole : Map (GraphInput original) (paths X.family.total)
  lower : whole.thenMap (endpoint X.family.total false) = oldValue drawLower drawBody original
  upper : whole.thenMap (endpoint X.family.total true) = drawnValue drawLower original drawn drawnOver
  projects : whole.thenMap (applyPaths X.family.projection) =
    (drawnArgument drawLower original).thenMap (constant U.family.total)

section Moving

variable (base : Map A (paths D)) (lower : Map U.family.total (paths V.family.total))
  (body : Map X.family.total (paths Y.family.total))
  (lowerBase : lower.thenMap (applyPaths V.family.projection) = U.family.projection.thenMap base)
  (bodyBase : body.thenMap (applyPaths Y.family.projection) = X.family.projection.thenMap lower)
  {endBase : Map R D} (endLower : FamilyMap W.family.projection V.family.projection endBase)
  (endBody : FamilyMap Z.family.projection Y.family.projection endLower.value)
  (baseGraph : drawBase.thenMap base = endBase.thenMap (constant D))
  (bodyGraph : drawBody.value.thenMap body = endBody.value.thenMap (constant Y.family.total))
  (choice : ArgumentSection (clockLower base lower lowerBase)) (endChoice : ArgumentSection endLower)
  (arguments : GraphArguments base lower lowerBase drawLower endLower choice endChoice)
  (values : GraphPaths drawLower drawBody original drawn drawnOver)

private abbrev finalBase := (originalBase original).thenMap endBase
private abbrev targetBase := (drop Q).thenMap (finalBase (endBase := endBase) original)
private abbrev Target := Arguments (V := V) (targetBase (endBase := endBase) original)
private abbrev direct := (drop Q).thenMap (original.thenMap (compactMapWithSection endLower endBody endChoice).value)
private abbrev moved := (cylinderMap drawn).thenMap (cylinderWithSection base lower body lowerBase bodyBase choice)
private abbrev chart := (cylinderMap drawn).thenMap (nameSection U X)
private abbrev graphParameter := cylinderMap (originalBase original)

include baseGraph in
private theorem graphBase : (cylinderMap drawBase).thenMap (evaluate base) = (drop R).thenMap endBase :=
  (evaluate_pre drawBase base).symm.trans ((congrArg evaluate baseGraph).trans (evaluate_constant endBase))

include drawnOver in
private theorem chart_reads {d : Nat} (point : (Cylinder Q).At d) :
    ((chart drawn).apply point).1 = (cylinderMap drawBase).apply ((graphParameter original).apply point) := by
  have named : ((chart drawn).apply point).1 = ((drawn.apply point.1).1, point.2) :=
    congrArg (fun map => map.apply ((cylinderMap drawn).apply point)) (nameSection_parameter U X)
  have fits : (drawn.apply point.1).1 = drawBase.apply ((originalBase original).apply point.1) :=
    congrArg (fun map => map.apply point.1) drawnOver
  exact named.trans (Prod.ext fits rfl)

private theorem direct_over : (direct original endLower endBody endChoice).thenMap (fibrant V Y).family.projection =
    targetBase (endBase := endBase) original :=
  Map.equal_of_apply_eq fun point => (compactMapWithSection endLower endBody endChoice).over (original.apply point.1)

include drawnOver baseGraph in
private theorem moved_over : (moved drawn base lower body lowerBase bodyBase choice).thenMap (fibrant V Y).family.projection =
    targetBase (endBase := endBase) original :=
  Map.equal_of_apply_eq fun point =>
    ((compactMapWithSection (clockLower base lower lowerBase) (clockBody base lower body lowerBase bodyBase) choice).over
      ((chart drawn).apply point)).trans
      ((congrArg (evaluate base).apply (chart_reads original drawn drawnOver point)).trans
        (congrArg (fun map => map.apply ((graphParameter original).apply point)) (graphBase base baseGraph)))

private def sourceRequest {d : Nat} (point : (Target (V := V) (endBase := endBase) original).At d) :
    (Arguments (V := V) endBase).At d :=
  ⟨((originalBase original).apply point.val.1.1, point.val.2), point.property⟩

private def oldArgument : Map (Target (V := V) (endBase := endBase) original) (GraphInput original) where
  apply point := ⟨(point.val.1.1, endChoice.choose.apply (sourceRequest original point)),
    endChoice.parameter (sourceRequest original point)⟩
  natural point sub := Subtype.ext (Prod.ext rfl ((endChoice.choose.natural (sourceRequest original point) sub).trans
    (congrArg endChoice.choose.apply (Subtype.ext (Prod.ext ((originalBase original).natural point.val.1.1 sub) rfl)))))

private def clockRequest {d : Nat} (point : (Target (V := V) (endBase := endBase) original).At d) :
    (Arguments (V := V) (evaluate base)).At d :=
  ⟨(((chart drawn).apply point.val.1).1, point.val.2), point.property.trans
    (((congrArg (evaluate base).apply (chart_reads original drawn drawnOver point.val.1)).trans
      (congrArg (fun map => map.apply ((graphParameter original).apply point.val.1)) (graphBase base baseGraph))).symm)⟩

include arguments in
private theorem clockArgument {d : Nat} (point : (Target (V := V) (endBase := endBase) original).At d) :
    (lowerDrop U).value.apply (choice.choose.apply (clockRequest original drawn drawnOver base baseGraph point)) =
      (drawnArgument drawLower original).apply ((oldArgument original endLower endChoice).apply point) := by
  let request := clockRequest original drawn drawnOver base baseGraph point
  let parameter := (graphParameter original).apply point.val.1
  have newFits := request.property.trans (congrArg (evaluate base).apply (chart_reads original drawn drawnOver point.val.1))
  have change : request = ⟨((cylinderMap drawBase).apply parameter, point.val.2), newFits⟩ :=
    Subtype.ext (Prod.ext (chart_reads original drawn drawnOver point.val.1) rfl)
  exact (congrArg (fun site => (lowerDrop U).value.apply (choice.choose.apply site)) change).trans
    (arguments parameter point.val.2 newFits point.property)

include drawnOver in
private theorem clockTime {d : Nat} (point : (Target (V := V) (endBase := endBase) original).At d) :
    (choice.choose.apply (clockRequest original drawn drawnOver base baseGraph point)).1.2 = point.val.1.2 :=
  congrArg Prod.snd ((choice.parameter (clockRequest original drawn drawnOver base baseGraph point)).trans
    (chart_reads original drawn drawnOver point.val.1))

include drawnOver baseGraph arguments in
private theorem lower_reads {d : Nat} (point : (Target (V := V) (endBase := endBase) original).At d) :
    (evaluate lower).apply ((drawnArgument drawLower original).apply ((oldArgument original endLower endChoice).apply point),
      point.val.1.2) = point.val.2 := by
  let request := clockRequest original drawn drawnOver base baseGraph point
  have actual := choice.argument request
  change (evaluate lower).apply ((lowerDrop U).value.apply (choice.choose.apply request), (choice.choose.apply request).1.2) =
    point.val.2 at actual
  exact (congrArg (evaluate lower).apply (Prod.ext
    (clockArgument drawLower original drawn drawnOver base lower lowerBase endLower baseGraph choice endChoice arguments point)
    (clockTime original drawn drawnOver base lower lowerBase baseGraph choice point))).symm.trans actual

private def twoClocks : Map (Cylinder (Target (V := V) (endBase := endBase) original)) (Cylinder X.family.total) where
  apply point := ((evaluate values.whole).apply ((oldArgument original endLower endChoice).apply point.1, point.2), point.1.val.1.2)
  natural point sub := Prod.ext
    (((evaluate values.whole).natural _ sub).trans (congrArg (evaluate values.whole).apply
      (Prod.ext ((oldArgument original endLower endChoice).natural point.1 sub) rfl))) rfl

private abbrev timedValues := (twoClocks drawLower drawBody original drawn drawnOver endLower endChoice values).thenMap (evaluate body)

private theorem value_over {d : Nat} (point : (Cylinder (Target (V := V) (endBase := endBase) original)).At d) :
    X.family.projection.apply ((twoClocks drawLower drawBody original drawn drawnOver endLower endChoice values).apply point).1 =
      (drawnArgument drawLower original).apply ((oldArgument original endLower endChoice).apply point.1) := by
  have same := (evaluate_post values.whole X.family.projection).symm.trans
    ((congrArg evaluate values.projects).trans (evaluate_constant (drawnArgument drawLower original)))
  exact congrArg (fun map => map.apply ((oldArgument original endLower endChoice).apply point.1, point.2)) same

include bodyBase baseGraph arguments in
private theorem timedValues_over :
    (timedValues drawLower drawBody original drawn drawnOver body endLower endChoice values).thenMap Y.family.projection =
      (drop (Target (V := V) (endBase := endBase) original)).thenMap (argument (V := V) (targetBase original)) := by
  apply Map.equal_of_apply_eq
  intro d point
  let atClock := (twoClocks drawLower drawBody original drawn drawnOver endLower endChoice values).apply point
  have projected := (evaluate_post body Y.family.projection).symm.trans
    ((congrArg evaluate bodyBase).trans (evaluate_pre X.family.projection lower))
  calc
    Y.family.projection.apply ((evaluate body).apply atClock) =
        (evaluate lower).apply (X.family.projection.apply atClock.1, atClock.2) :=
      congrArg (fun map => map.apply atClock) projected
    _ = (evaluate lower).apply ((drawnArgument drawLower original).apply ((oldArgument original endLower endChoice).apply point.1),
        point.1.val.1.2) :=
      congrArg (evaluate lower).apply (Prod.ext (value_over drawLower drawBody original drawn drawnOver endLower endChoice values point) rfl)
    _ = point.1.val.2 :=
      lower_reads drawLower original drawn drawnOver base lower lowerBase endLower baseGraph choice endChoice arguments point.1

private def targetBodyPath := readPath (timedValues drawLower drawBody original drawn drawnOver body endLower endChoice values)

include bodyBase baseGraph arguments in
private theorem targetBodyPath_over :
    (targetBodyPath drawLower drawBody original drawn drawnOver body endLower endChoice values).thenMap (applyPaths Y.family.projection) =
      (argument (V := V) (targetBase (endBase := endBase) original)).thenMap (constant V.family.total) :=
  (readPath_post (timedValues drawLower drawBody original drawn drawnOver body endLower endChoice values) Y.family.projection).symm.trans
    ((congrArg readPath (timedValues_over drawLower drawBody original drawn drawnOver base lower body lowerBase bodyBase endLower
      baseGraph choice endChoice arguments values)).trans (readPath_constant (argument (V := V) (targetBase original))))

include bodyGraph in
private theorem direct_body : (targetBodyPath drawLower drawBody original drawn drawnOver body endLower endChoice values).thenMap
    (endpoint Y.family.total false) = atArgument (targetBase original) (direct original endLower endBody endChoice)
      (direct_over original endLower endBody endChoice) := by
  refine (readPath_end (timedValues drawLower drawBody original drawn drawnOver body endLower endChoice values) false).trans ?_
  apply Map.equal_of_apply_eq
  intro d point
  let old := (oldArgument original endLower endChoice).apply point
  have lowerRead := congrArg (fun map => map.apply old) ((evaluate_signed values.whole false).trans values.lower)
  have stays := (evaluate_pre drawBody.value body).symm.trans
    ((congrArg evaluate bodyGraph).trans (evaluate_constant endBody.value))
  let source := (atArgument (originalBase original) original rfl).apply old
  change (evaluate body).apply (((endpointMap (GraphInput original) false).thenMap (evaluate values.whole)).apply old,
    point.val.1.2) = _
  calc
    (evaluate body).apply (((endpointMap (GraphInput original) false).thenMap (evaluate values.whole)).apply old,
        point.val.1.2) = (evaluate body).apply (drawBody.value.apply source, point.val.1.2) :=
      congrArg (evaluate body).apply (Prod.ext lowerRead rfl)
    _ = endBody.value.apply source := congrArg (fun map => map.apply (source, point.val.1.2)) stays
    _ = _ := (evaluate_moved endLower endBody endChoice (original.apply point.val.1.1) point.val.2 point.property).symm

include arguments in
private theorem moved_body : (targetBodyPath drawLower drawBody original drawn drawnOver body endLower endChoice values).thenMap
    (endpoint Y.family.total true) = atArgument (targetBase original) (moved drawn base lower body lowerBase bodyBase choice)
      (moved_over original drawn drawnOver base lower body lowerBase bodyBase baseGraph choice) := by
  refine (readPath_end (timedValues drawLower drawBody original drawn drawnOver body endLower endChoice values) true).trans ?_
  apply Map.equal_of_apply_eq
  intro d point
  let old := (oldArgument original endLower endChoice).apply point
  have upperRead := congrArg (fun map => map.apply old) ((evaluate_signed values.whole true).trans values.upper)
  let request := clockRequest original drawn drawnOver base baseGraph point
  let chosen := choice.choose.apply request
  let named := (chart drawn).apply point.val.1
  let before := (cylinderMap drawn).apply point.val.1
  have chosenAt := choice.parameter request
  have atClock : (clocked U).family.projection.apply chosen = (Cylinder A).restrict named.1 CubeSub.identity :=
    chosenAt.trans ((Cylinder A).identity named.1).symm
  have namedBase : named.1 = (before.1.1, before.2) :=
    congrArg (fun map => map.apply before) (nameSection_parameter U X)
  have atOld : U.family.projection.apply ((lowerDrop U).value.apply chosen) = A.restrict before.1.1 CubeSub.identity :=
    (congrArg Prod.fst (chosenAt.trans namedBase)).trans (A.identity _).symm
  let selected := DependentProduct.evaluate ((encodeMap (clocked U).family (clockedBody U X).family).apply named) chosen chosenAt
  have selectedBody : (bodyDrop U X).value.apply selected = (drawnValue drawLower original drawn drawnOver).apply old := by
    have graphArg := clockArgument drawLower original drawn drawnOver base lower lowerBase endLower baseGraph choice endChoice arguments point
    have chartRead := nameSection_probe U X before CubeSub.identity chosen atClock atOld
    have atGraph : U.family.projection.apply ((drawnArgument drawLower original).apply old) =
        A.restrict before.1.1 CubeSub.identity :=
      (congrArg U.family.projection.apply graphArg).symm.trans atOld
    exact chartRead.trans (DependentProduct.Section.apply_arg_eq ((encodeMap U.family X.family).apply before.1).2
      CubeSub.identity graphArg atOld atGraph)
  have selectedTime : selected.1.1.2 = point.val.1.2 :=
    (congrArg (fun arg : (clocked U).family.total.At d => arg.1.2)
      (DependentProduct.evaluate_at ((encodeMap (clocked U).family (clockedBody U X).family).apply named) chosen chosenAt)).trans
      (clockTime original drawn drawnOver base lower lowerBase baseGraph choice point)
  have clockResult := evaluate_moved (clockLower base lower lowerBase) (clockBody base lower body lowerBase bodyBase)
    choice named point.val.2 request.property
  exact (congrArg (evaluate body).apply (Prod.ext (upperRead.trans selectedBody.symm) selectedTime.symm)).trans clockResult.symm

/-- At each original clock position, compare the direct compact function
    to the moved one by abstracting the entire relative body path. -/
def slice : Map (Cylinder Q) (paths (fibrant V Y).family.total) :=
  assemble (targetBase original) (targetBodyPath drawLower drawBody original drawn drawnOver body endLower endChoice values)
    (targetBodyPath_over drawLower drawBody original drawn drawnOver base lower body lowerBase bodyBase endLower
      baseGraph choice endChoice arguments values)

theorem slice_projects :
    (slice drawLower drawBody original drawn drawnOver base lower body lowerBase bodyBase endLower baseGraph choice endChoice arguments values).thenMap
        (applyPaths (fibrant V Y).family.projection) = (targetBase (endBase := endBase) original).thenMap (constant D) :=
  assemble_projects _ _ _

include bodyGraph in
theorem slice_lower :
    (slice drawLower drawBody original drawn drawnOver base lower body lowerBase bodyBase endLower baseGraph choice endChoice arguments values).thenMap
      (endpoint (fibrant V Y).family.total false) = direct original endLower endBody endChoice :=
  assemble_endpoint _ _ _ false _ _ (direct_body drawLower drawBody original drawn drawnOver body endLower endBody bodyGraph endChoice values)

theorem slice_upper :
    (slice drawLower drawBody original drawn drawnOver base lower body lowerBase bodyBase endLower baseGraph choice endChoice arguments values).thenMap
      (endpoint (fibrant V Y).family.total true) = moved drawn base lower body lowerBase bodyBase choice :=
  assemble_endpoint _ _ _ true _ _ (moved_body drawLower drawBody original drawn drawnOver base lower body lowerBase bodyBase endLower
    baseGraph choice endChoice arguments values)

private def swapClock (Q : Context.{u}) : Map (Cylinder (Cylinder Q)) (Cylinder (Cylinder Q)) where
  apply point := ((point.1.1, point.2), point.1.2)
  natural _ _ := rfl

private abbrev swapRead (named : Map (Cylinder Q) (paths (fibrant V Y).family.total)) :=
  readPath ((swapClock Q).thenMap (evaluate named))

private theorem swapRead_end (named : Map (Cylinder Q) (paths (fibrant V Y).family.total)) (side : Bool) :
    (readPath (swapRead named)).thenMap (endpoint (paths (fibrant V Y).family.total) side) =
      readPath (named.thenMap (endpoint (fibrant V Y).family.total side)) := by
  refine (readPath_end (swapRead named) side).trans ?_
  refine (readPath_pre (endpointMap Q side) ((swapClock Q).thenMap (evaluate named))).symm.trans ?_
  exact congrArg readPath (evaluate_signed named side)

/-- A whole path of compact trajectories from the constant direct
    comparison to the chosen native Π motion. The original clock and
    the comparison clock are distinct cubical directions. -/
def whole : Map Q (paths (paths (fibrant V Y).family.total)) :=
  readPath (swapRead (slice drawLower drawBody original drawn drawnOver base lower body lowerBase bodyBase endLower
    baseGraph choice endChoice arguments values))

include bodyGraph in
theorem whole_lower :
    (whole drawLower drawBody original drawn drawnOver base lower body lowerBase bodyBase endLower baseGraph choice endChoice arguments values).thenMap
      (endpoint (paths (fibrant V Y).family.total) false) =
      (original.thenMap (compactMapWithSection endLower endBody endChoice).value).thenMap (constant (fibrant V Y).family.total) :=
  (swapRead_end _ false).trans
    ((congrArg readPath (slice_lower drawLower drawBody original drawn drawnOver base lower body lowerBase bodyBase endLower endBody
      baseGraph bodyGraph choice endChoice arguments values)).trans (readPath_constant _))

theorem whole_upper :
    (whole drawLower drawBody original drawn drawnOver base lower body lowerBase bodyBase endLower baseGraph choice endChoice arguments values).thenMap
      (endpoint (paths (fibrant V Y).family.total) true) =
      drawn.thenMap (productMotionWithSection base lower body lowerBase bodyBase choice) :=
  (swapRead_end _ true).trans
    ((congrArg readPath (slice_upper drawLower drawBody original drawn drawnOver base lower body lowerBase bodyBase endLower
      baseGraph choice endChoice arguments values)).trans (readPath_pre drawn _))

theorem whole_projects :
    (whole drawLower drawBody original drawn drawnOver base lower body lowerBase bodyBase endLower baseGraph choice endChoice arguments values).thenMap
      (applyPaths (applyPaths (fibrant V Y).family.projection)) =
      ((finalBase (endBase := endBase) original).thenMap (constant D)).thenMap (constant (paths D)) := by
  let component := slice drawLower drawBody original drawn drawnOver base lower body lowerBase bodyBase endLower
    baseGraph choice endChoice arguments values
  have named : ((swapClock Q).thenMap (evaluate component)).thenMap (fibrant V Y).family.projection =
      (drop (Cylinder Q)).thenMap (targetBase (endBase := endBase) original) :=
    (congrArg (swapClock Q).thenMap (evaluate_post component (fibrant V Y).family.projection).symm).trans
      ((congrArg (fun map => (swapClock Q).thenMap (evaluate map))
        (slice_projects drawLower drawBody original drawn drawnOver base lower body lowerBase bodyBase endLower
          baseGraph choice endChoice arguments values)).trans
        (congrArg (swapClock Q).thenMap (evaluate_constant (targetBase (endBase := endBase) original))))
  have projected : (swapRead component).thenMap (applyPaths (fibrant V Y).family.projection) =
      (targetBase (endBase := endBase) original).thenMap (constant D) :=
    (readPath_post ((swapClock Q).thenMap (evaluate component)) (fibrant V Y).family.projection).symm.trans
      ((congrArg readPath named).trans (readPath_constant _))
  exact (readPath_post (swapRead component) (applyPaths (fibrant V Y).family.projection)).symm.trans
    ((congrArg readPath projected).trans
      (readPath_constant ((finalBase (endBase := endBase) original).thenMap (constant D))))

end Moving
end
end NatCubical.Glue.Sections.SignatureNativePiGraphHomotopy
