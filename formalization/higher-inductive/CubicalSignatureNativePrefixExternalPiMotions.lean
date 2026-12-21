import CubicalSignatureNativePrefixExternalEndpointMotions
import CubicalSignatureNativePrefixInfinitaryCodeSemantics

namespace NatCubical.Glue.Sections.SignatureNativePrefixExternalPiMotions

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Scope Host RawTerm)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixExternalEndpointArguments (Frame opened)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixPiEndpoints (pi)
open SignatureNativePrefixInfinitaryCodeSemantics (Meaning product product_endpoint)
open DependentProduct (displayed Section productMap productMap_then mappedSection_apply)
open SmallDisplayedProducts (encodeMap decodeMap encodeMap_decodeMap)
open NatCubical.DependentVectors (pathArgument_natural)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)
open BrownMappingPaths (paths endpoint applyPaths constant)
open BoundSides (CubeSub)

universe u x y

noncomputable section

namespace Native

open SignatureNativePrefixExternalEndpointArguments.Native
  (openedFrame lower upper cartesian lowerMotions bodyMotions exterior timeAt probeArgument probeArgument_base
   probeArgument_slot moveProbe moveProbe_over probeArgument_motion)

private theorem exterior_then {d e k : Nat} (probe : CubeSub (d+1) e) (move : CubeSub e k) :
    (exterior probe).thenDo move = exterior (probe.thenDo move) :=
  cube_compose _ _ _

private theorem exterior_lift {d e k : Nat} (move : CubeSub d e) (probe : CubeSub (e+1) k) :
    exterior (move.lift.thenDo probe) = move.thenDo (exterior probe) := by
  change CubeSub.weaken.thenDo (move.lift.thenDo probe) = _
  rw [← cube_compose, weaken_lift, cube_compose]

private theorem time_then {d e k : Nat} (probe : CubeSub (d+1) e) (move : CubeSub e k) :
    (timeAt probe).thenDo move = move.lift.thenDo (timeAt (probe.thenDo move)) :=
  (pathArgument_natural (probe 0) move).symm

private theorem cube_eq {d e : Nat} {first next : CubeSub d e} (same : first = next) : CubeEquivalent first next := by
  cases same
  exact fun _ _ => rfl

private theorem time_equiv {d e : Nat} {first next : CubeSub (d+1) e} (same : CubeEquivalent first next) :
    CubeEquivalent (timeAt first) (timeAt next) :=
  fun axis values => Fin.cases (same 0 values) (fun _ => rfl) axis

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  {scope : Scope.{u}} (site : Frame P scope) (domain : Fibrant.{u+1,u} scope.base)
  (body : Endpoint (openedFrame site domain).input) (motion : Motions body)

private abbrev Base (X : C.Obj) := site.input.space X
private abbrev Lo (X : C.Obj) := ((lower site domain).family X).family
private abbrev Hi (X : C.Obj) := ((upper site domain body).family X).family
private abbrev Raw (X : C.Obj) := displayed (Lo site domain X).projection (Hi site domain body X).projection
private abbrev slot (X : C.Obj) := (domain.family.reindexFamilyMap (site.parameter.map X)).value
private abbrev liftArgument (X : C.Obj) := domain.family.reindexLift (site.parameter.map X)

abbrev Arg (X : C.Obj) := Lo site domain X

abbrev Body (X : C.Obj) := Hi site domain body X

abbrev Compact := pi (lower site domain) (upper site domain body) (cartesian site domain)

section Pointwise

variable {X Y : C.Obj} (f : C.Hom X Y)
private abbrev baseMove := site.input.motion f
private abbrev hiMove := (bodyMotions site domain body motion).value f

variable {d : Nat} (point : (Base site (P f).apex).At d)
  (table : Section (Lo site domain (P f).apex).projection (Hi site domain body (P f).apex).projection point)

private abbrev Probe {e : Nat} (probe : CubeSub (d+1) e) (arg : (Lo site domain Y).total.At e) :=
  (Lo site domain Y).projection.apply arg = (Base site Y).restrict ((baseMove site f).apply point) probe

section Generalized

variable {e : Nat} (probe : CubeSub (d+1) e) (arg : (Lo site domain Y).total.At e)
  (named : Probe site domain f point probe arg)

private abbrev before := probeArgument site domain f point probe arg named
private abbrev beforeAt := probeArgument_base site domain f point probe arg named
private abbrev beforeValue := table.apply (exterior probe) (before site domain f point probe arg named)
  (beforeAt site domain f point probe arg named)
private abbrev movedValue := moveProbe site domain f point probe arg named body motion table

private theorem before_restrict {k : Nat} (move : CubeSub e k)
    (after : Probe site domain f point (probe.thenDo move) ((Lo site domain Y).total.restrict arg move)) :
    (Lo site domain (P f).apex).total.restrict (before site domain f point probe arg named) move =
      before site domain f point (probe.thenDo move) ((Lo site domain Y).total.restrict arg move) after := by
  let old := before site domain f point probe arg named
  let nextArg := (Lo site domain Y).total.restrict arg move
  apply (liftArgument site domain (P f).apex).ext
  · exact ((Lo site domain (P f).apex).projection.natural old move).symm.trans
      ((congrArg (fun base => (Base site (P f).apex).restrict base move) (beforeAt site domain f point probe arg named)).trans
        (((Base site (P f).apex).compose point (exterior probe) move).trans
          ((congrArg ((Base site (P f).apex).restrict point) (exterior_then probe move)).trans
            (beforeAt site domain f point (probe.thenDo move) nextArg after).symm)))
  · exact ((slot site domain (P f).apex).natural old move).symm.trans
      ((congrArg (fun value => domain.family.total.restrict value move) (probeArgument_slot site domain f point probe arg named)).trans
        (((slot site domain Y).natural arg move).trans
          (probeArgument_slot site domain f point (probe.thenDo move) nextArg after).symm))

private theorem beforeValue_restrict {k : Nat} (move : CubeSub e k)
    (after : Probe site domain f point (probe.thenDo move) ((Lo site domain Y).total.restrict arg move)) :
    (Hi site domain body (P f).apex).total.restrict (beforeValue site domain body f point table probe arg named) move =
      beforeValue site domain body f point table (probe.thenDo move) ((Lo site domain Y).total.restrict arg move) after := by
  let old := before site domain f point probe arg named
  let restricted := (Lo site domain (P f).apex).total.restrict old move
  have atOld : (Lo site domain (P f).apex).projection.apply restricted =
      (Base site (P f).apex).restrict point ((exterior probe).thenDo move) :=
    ((Lo site domain (P f).apex).projection.natural old move).symm.trans
      ((congrArg (fun base => (Base site (P f).apex).restrict base move) (beforeAt site domain f point probe arg named)).trans
        ((Base site (P f).apex).compose point (exterior probe) move))
  have atNext := atOld.trans (congrArg ((Base site (P f).apex).restrict point) (exterior_then probe move))
  exact (table.natural (exterior probe) old _ move atOld).trans
    ((table.congruent (cube_eq (exterior_then probe move)) restricted atOld atNext).trans
      (table.apply_arg_eq (exterior (probe.thenDo move)) (before_restrict site domain f point probe arg named move after) atNext _))

private theorem movedValue_restrict {k : Nat} (move : CubeSub e k)
    (after : Probe site domain f point (probe.thenDo move) ((Lo site domain Y).total.restrict arg move)) :
    (Hi site domain body Y).total.restrict (movedValue site domain body motion f point table probe arg named) move =
      movedValue site domain body motion f point table (probe.thenDo move) ((Lo site domain Y).total.restrict arg move) after := by
  let original := beforeValue site domain body f point table probe arg named
  let trajectory := hiMove site domain body motion f
  let whole := trajectory.apply original
  let target := (Hi site domain body Y).total
  exact (target.compose whole (timeAt probe) move).trans
    ((congrArg (target.restrict whole) (time_then probe move)).trans
      ((target.compose whole move.lift (timeAt (probe.thenDo move))).symm.trans
        (congrArg (fun cube => target.restrict cube (timeAt (probe.thenDo move)))
          ((trajectory.natural original move).trans
            (congrArg trajectory.apply (beforeValue_restrict site domain body f point table probe arg named move after))))))

end Generalized

private theorem movedValue_congruent {e : Nat} {first next : CubeSub (d+1) e} (same : CubeEquivalent first next)
    (arg : (Lo site domain Y).total.At e) (named : Probe site domain f point first arg)
    (after : Probe site domain f point next arg) :
    movedValue site domain body motion f point table first arg named =
      movedValue site domain body motion f point table next arg after := by
  let old := before site domain f point first arg named
  have exteriorEq := same.before (CubeSub.weaken : CubeSub d (d+1))
  have baseSame := (Base site (P f).apex).congruent point exteriorEq
  have oldAt := (beforeAt site domain f point first arg named).trans baseSame
  have source : old = before site domain f point next arg after :=
    (liftArgument site domain (P f).apex).ext (oldAt.trans (beforeAt site domain f point next arg after).symm)
      ((probeArgument_slot site domain f point first arg named).trans (probeArgument_slot site domain f point next arg after).symm)
  have values := (table.congruent exteriorEq old (beforeAt site domain f point first arg named) oldAt).trans
    (table.apply_arg_eq (exterior next) source oldAt (beforeAt site domain f point next arg after))
  let trajectory := hiMove site domain body motion f
  let target := (Hi site domain body Y).total
  exact (target.congruent (trajectory.apply (beforeValue site domain body f point table first arg named)) (time_equiv same)).trans
    (congrArg (fun value => target.restrict (trajectory.apply value) (timeAt next)) values)

/-- The whole dependent product section assembled from generalized probe
    evaluations. The original external slot is held fixed in the motion. -/
def moveSection : Section (Lo site domain Y).projection (Hi site domain body Y).projection
    ((baseMove site f).apply point) where
  apply := movedValue site domain body motion f point table
  atArgument probe arg named := moveProbe_over site domain f point probe arg named body motion table
  natural probe arg named move after := movedValue_restrict site domain body motion f point table probe arg named move after
  congruent same arg named after := movedValue_congruent site domain body motion f point table same arg named after


end Pointwise

section RawMotion

variable {X Y : C.Obj} (f : C.Hom X Y)

private theorem moved_restrict {d e : Nat} (source : (Raw site domain body (P f).apex).total.At d)
    (outer : CubeSub d e) :
    HEq ((moveSection site domain body motion f source.1 source.2).restrict outer.lift)
      (moveSection site domain body motion f
        (((Raw site domain body (P f).apex).total.restrict source outer).1)
        (((Raw site domain body (P f).apex).total.restrict source outer).2)) := by
  let restricted := (Raw site domain body (P f).apex).total.restrict source outer
  have atBase : (Base site Y).restrict ((baseMove site f).apply source.1) outer.lift =
      (baseMove site f).apply restricted.1 := (baseMove site f).natural source.1 outer
  apply Section.dependent_ext atBase
  intro k probe arg named after
  let combined := outer.lift.thenDo probe
  have atCombined : Probe site domain f source.1 combined arg :=
    named.trans ((Base site Y).compose ((baseMove site f).apply source.1) outer.lift probe)
  let beforeArg := before site domain f source.1 combined arg atCombined
  let nextArg := before site domain f restricted.1 probe arg after
  have atNext : (Lo site domain (P f).apex).projection.apply nextArg =
      (Base site (P f).apex).restrict source.1 (outer.thenDo (exterior probe)) :=
    (beforeAt site domain f restricted.1 probe arg after).trans ((Base site (P f).apex).compose source.1 outer (exterior probe))
  have atOld := (beforeAt site domain f source.1 combined arg atCombined).trans
    (congrArg ((Base site (P f).apex).restrict source.1) (exterior_lift outer probe))
  have equal : beforeArg = nextArg :=
    (liftArgument site domain (P f).apex).ext (atOld.trans atNext.symm)
      ((probeArgument_slot site domain f source.1 combined arg atCombined).trans
        (probeArgument_slot site domain f restricted.1 probe arg after).symm)
  have selection :=
    (source.2.congruent (cube_eq (exterior_lift outer probe)) beforeArg
      (beforeAt site domain f source.1 combined arg atCombined) atOld).trans
      (source.2.apply_arg_eq (outer.thenDo (exterior probe)) equal atOld atNext)
  exact congrArg (fun value => (Hi site domain body Y).total.restrict
    ((hiMove site domain body motion f).apply value) (timeAt probe)) selection

/-- The dependent section assembled from all generalized target probes
    is natural under the exterior cubes. -/
def rawMotion : Map (Raw site domain body (P f).apex).total (paths (Raw site domain body Y).total) where
  apply source := ⟨(baseMove site f).apply source.1, moveSection site domain body motion f source.1 source.2⟩
  natural source outer :=
    Sigma.ext ((baseMove site f).natural source.1 outer) (moved_restrict site domain body motion f source outer)

private theorem exterior_close {d e : Nat} (side : Bool) (probe : CubeSub d e) :
    exterior ((CubeSub.close side).thenDo probe) = probe := by
  change CubeSub.weaken.thenDo ((CubeSub.close side).thenDo probe) = probe
  rw [← cube_compose, weaken_close, cube_left_identity]

private theorem time_close {d e : Nat} (side : Bool) (probe : CubeSub d e) :
    timeAt ((CubeSub.close side).thenDo probe) = CubeSub.close side := by
  cases side <;> rfl

private theorem keepsSlot {U V : C.Obj} (move : C.Hom U V) :
    ((lower site domain).change move).value.thenMap (slot site domain V) = slot site domain U :=
  SignatureNativePrefixCodeLineEndpointSubstitution.change_reads
    (SignatureNativePrefixExternalEndpointArguments.fixed (P := P) domain) site.parameter move

private abbrev rawChange {U V : C.Obj} (move : C.Hom U V) :=
  productMap ((lower site domain).change move) ((upper site domain body).change move) (cartesian site domain move)

private theorem raw_signed (side : Bool) {base : Map (Base site (P f).apex) (Base site Y)}
    (domainMap : FamilyMap (Lo site domain (P f).apex).projection (Lo site domain Y).projection base)
    (bodyMap : FamilyMap (Hi site domain body (P f).apex).projection (Hi site domain body Y).projection domainMap.value)
    (lift : domainMap.Lift)
    (readSlot : domainMap.value.thenMap (slot site domain Y) = slot site domain (P f).apex)
    (readBase : (baseMove site f).thenMap (endpoint (Base site Y) side) = base)
    (readBody : (hiMove site domain body motion f).thenMap (endpoint (Hi site domain body Y).total side) = bodyMap.value) :
    (rawMotion site domain body motion f).thenMap (endpoint (Raw site domain body Y).total side) =
      (productMap domainMap bodyMap lift).value := by
  apply Map.equal_of_apply_eq
  intro d source
  have atBase := congrArg (fun map => map.apply source.1) readBase
  refine Sigma.ext atBase (Section.dependent_ext atBase ?_)
  intro e probe arg named after
  let wholeProbe := (CubeSub.close side).thenDo probe
  have atWhole : Probe site domain f source.1 wholeProbe arg :=
    named.trans ((Base site Y).compose ((baseMove site f).apply source.1) (CubeSub.close side) probe)
  let oldArg := before site domain f source.1 wholeProbe arg atWhole
  let oldValue := beforeValue site domain body f source.1 source.2 wholeProbe arg atWhole
  have oldAt : (Lo site domain (P f).apex).projection.apply oldArg = (Base site (P f).apex).restrict source.1 probe :=
    (beforeAt site domain f source.1 wholeProbe arg atWhole).trans
      (congrArg ((Base site (P f).apex).restrict source.1) (exterior_close side probe))
  let image := domainMap.value.apply oldArg
  have namedImage : (Lo site domain Y).projection.apply image = (Base site Y).restrict (base.apply source.1) probe :=
    (domainMap.over oldArg).trans ((congrArg base.apply oldAt).trans (base.natural source.1 probe).symm)
  have sameArg : image = arg :=
    (liftArgument site domain Y).ext (namedImage.trans after.symm)
      ((congrArg (fun map => map.apply oldArg) readSlot).trans
        (probeArgument_slot site domain f source.1 wholeProbe arg atWhole))
  let trajectory := hiMove site domain body motion f
  change (Hi site domain body Y).total.restrict (trajectory.apply oldValue) (timeAt wholeProbe) =
    (DependentProduct.mappedSection domainMap bodyMap lift source.2).apply probe arg after
  exact (congrArg ((Hi site domain body Y).total.restrict (trajectory.apply oldValue)) (time_close side probe)).trans
    ((congrArg (fun map => map.apply oldValue) readBody).trans
      ((congrArg bodyMap.value.apply (source.2.congruent (cube_eq (exterior_close side probe)) oldArg
        (beforeAt site domain f source.1 wholeProbe arg atWhole) oldAt)).trans
        ((mappedSection_apply domainMap bodyMap lift source.2 probe oldArg oldAt namedImage).symm.trans
          ((DependentProduct.mappedSection domainMap bodyMap lift source.2).apply_arg_eq probe sameArg namedImage after))))

private theorem raw_upper :
    (rawMotion site domain body motion f).thenMap (endpoint (Raw site domain body Y).total true) =
      (rawChange site domain body (P f).right).value :=
  raw_signed site domain body motion f true _ _ _ (keepsSlot site domain (P f).right)
    (site.input.motion_upper f) ((bodyMotions site domain body motion).upper f)

private theorem raw_lower :
    (rawMotion site domain body motion f).thenMap (endpoint (Raw site domain body Y).total false) =
      (rawChange site domain body (P f).left).value.thenMap (rawChange site domain body f).value := by
  let first := (lower site domain).change (P f).left
  let next := (lower site domain).change f
  let firstBody := (upper site domain body).change (P f).left
  let nextBody := (upper site domain body).change f
  let firstLift := cartesian site domain (P f).left
  let nextLift := cartesian site domain f
  let composed := firstLift.thenLift nextLift
  have slots : (first.value.thenMap next.value).thenMap (slot site domain Y) = slot site domain (P f).apex :=
    (congrArg first.value.thenMap (keepsSlot site domain f)).trans (keepsSlot site domain (P f).left)
  have signed := raw_signed site domain body motion f false (first.thenFamily next) (firstBody.thenFamily nextBody)
    composed slots (site.input.motion_lower f) ((bodyMotions site domain body motion).lower f)
  exact signed.trans (congrArg FamilyMap.value
    (productMap_then first firstBody next nextBody firstLift nextLift composed))


private theorem raw_graph :
    (rawChange site domain body (P f).graph).value.thenMap (rawMotion site domain body motion f) =
      (rawChange site domain body f).value.thenMap (constant (Raw site domain body Y).total) := by
  apply Map.equal_of_apply_eq
  intro d source
  have atBase : (baseMove site f).apply ((site.input.change (P f).graph).apply source.1) =
      (Base site Y).restrict ((site.input.change f).apply source.1) CubeSub.weaken :=
    congrArg (fun map => map.apply source.1) (site.input.motion_graph f)
  let draw := (rawChange site domain body (P f).graph).value.apply source
  let direct := (rawChange site domain body f).value.apply source
  refine Sigma.ext atBase ?_
  change HEq (moveSection site domain body motion f draw.1 draw.2) (direct.2.restrict CubeSub.weaken)
  refine Section.dependent_ext (a := (Lo site domain Y).projection) (b := (Hi site domain body Y).projection)
    atBase (first := moveSection site domain body motion f draw.1 draw.2)
    (after := direct.2.restrict CubeSub.weaken) ?_
  intro e probe argument named after
  let outer := exterior probe
  let clock := timeAt probe
  let apexArgument := before site domain f draw.1 probe argument named
  let picked := cartesian site domain (P f).graph
  have drawnOver : (Lo site domain (P f).apex).projection.apply apexArgument =
      (site.input.change (P f).graph).apply ((Base site X).restrict source.1 outer) :=
    (beforeAt site domain f draw.1 probe argument named).trans
      ((site.input.change (P f).graph).natural source.1 outer)
  let original := picked.lift ((Base site X).restrict source.1 outer) apexArgument drawnOver
  have originalOver : (Lo site domain X).projection.apply original = (Base site X).restrict source.1 outer :=
    picked.lift_parameter _ _ _
  have originalRead : ((lower site domain).change (P f).graph).value.apply original = apexArgument :=
    picked.lift_value _ _ _
  let originalValue := source.2.apply outer original originalOver
  let drawValue := beforeValue site domain body f draw.1 draw.2 probe argument named
  let first := (lower site domain).change (P f).graph
  let firstBody := (upper site domain body).change (P f).graph
  let next := (lower site domain).change f
  let nextBody := (upper site domain body).change f
  have drawValue_eq : drawValue = firstBody.value.apply originalValue := by
    let table := DependentProduct.mappedSection first firstBody picked source.2
    have atImage : (Lo site domain (P f).apex).projection.apply (first.value.apply original) =
          (Base site (P f).apex).restrict draw.1 outer :=
      (congrArg (Lo site domain (P f).apex).projection.apply originalRead).trans
        (beforeAt site domain f draw.1 probe argument named)
    exact (table.apply_arg_eq outer originalRead.symm (beforeAt site domain f draw.1 probe argument named) atImage).trans
      (mappedSection_apply first firstBody picked source.2 outer original originalOver atImage)
  let lowerTarget := (Lo site domain Y).total
  let lowerLine := (lowerMotions site domain).value f
  have rootLine : lowerLine.apply (first.value.apply original) =
      lowerTarget.restrict (next.value.apply original) CubeSub.weaken :=
    congrArg (fun map => map.apply original) ((lowerMotions site domain).graph f)
  have actualArgument : next.value.apply original = argument :=
    ((lowerTarget.identity (next.value.apply original)).symm.trans
      (lowerTarget.compose (next.value.apply original) CubeSub.weaken clock).symm).trans
      ((congrArg (fun cube => lowerTarget.restrict cube clock) rootLine.symm).trans
        ((congrArg (fun value => lowerTarget.restrict (lowerLine.apply value) clock) originalRead).trans
          (probeArgument_motion site domain f draw.1 probe argument named)))
  let codomain := (Hi site domain body Y).total
  let trajectory := hiMove site domain body motion f
  have totalLine : trajectory.apply (firstBody.value.apply originalValue) =
      codomain.restrict (nextBody.value.apply originalValue) CubeSub.weaken :=
    congrArg (fun map => map.apply originalValue) ((bodyMotions site domain body motion).graph f)
  have inputFits : (Lo site domain Y).projection.apply argument =
      (Base site Y).restrict ((site.input.change f).apply source.1) outer :=
    after.trans ((Base site Y).compose ((site.input.change f).apply source.1) CubeSub.weaken probe)
  have lands : (Lo site domain Y).projection.apply (next.value.apply original) =
      (Base site Y).restrict ((site.input.change f).apply source.1) outer :=
    (congrArg (Lo site domain Y).projection.apply actualArgument).trans inputFits
  let result := DependentProduct.mappedSection next nextBody (cartesian site domain f) source.2
  change codomain.restrict (trajectory.apply drawValue) clock = result.apply outer argument inputFits
  exact (congrArg (fun value => codomain.restrict (trajectory.apply value) clock) drawValue_eq).trans
    ((congrArg (fun cube => codomain.restrict cube clock) totalLine).trans
      ((codomain.compose (nextBody.value.apply originalValue) CubeSub.weaken clock).trans
        ((codomain.identity (nextBody.value.apply originalValue)).trans
          ((mappedSection_apply next nextBody (cartesian site domain f) source.2 outer original originalOver lands).symm.trans
            (result.apply_arg_eq outer actualArgument lands inputFits)))))


end RawMotion

section Compact

private abbrev selected := pi (lower site domain) (upper site domain body) (cartesian site domain)
abbrev encode (X : C.Obj) := encodeMap (Lo site domain X) (Hi site domain body X)
private abbrev decode (X : C.Obj) := decodeMap (Lo site domain X) (Hi site domain body X)

variable {X Y : C.Obj} (f : C.Hom X Y)

private def compactMotion : Map ((selected site domain body).family (P f).apex).family.total
    (paths ((selected site domain body).family Y).family.total) :=
  ((encode site domain body (P f).apex).thenMap (rawMotion site domain body motion f)).thenMap
    (applyPaths (decode site domain body Y))

private theorem compact_upper :
    (compactMotion site domain body motion f).thenMap (endpoint _ true) =
      ((selected site domain body).change (P f).right).value := by
  apply Map.equal_of_apply_eq
  intro d point
  let original := (encode site domain body (P f).apex).apply point
  let projected := (rawMotion site domain body motion f).apply original
  exact ((decode site domain body Y).natural projected (CubeSub.close true)).trans
    (congrArg (decode site domain body Y).apply
      (congrArg (fun map => map.apply original) (raw_upper site domain body motion f)))

private theorem compact_lower :
    (compactMotion site domain body motion f).thenMap (endpoint _ false) =
      ((selected site domain body).change (P f).left).value.thenMap ((selected site domain body).change f).value := by
  apply Map.equal_of_apply_eq
  intro d point
  let original := (encode site domain body (P f).apex).apply point
  let projected := (rawMotion site domain body motion f).apply original
  let middle := (rawChange site domain body (P f).left).value.apply original
  let later := (rawChange site domain body f).value
  exact ((decode site domain body Y).natural projected (CubeSub.close false)).trans
    ((congrArg (decode site domain body Y).apply
      (congrArg (fun map => map.apply original) (raw_lower site domain body motion f))).trans
      (congrArg (fun cube => (decode site domain body Y).apply (later.apply cube))
        (encodeMap_decodeMap (Lo site domain X) (Hi site domain body X) middle)).symm)

private theorem compact_graph :
    ((selected site domain body).change (P f).graph).value.thenMap (compactMotion site domain body motion f) =
      ((selected site domain body).change f).value.thenMap (constant ((selected site domain body).family Y).family.total) := by
  apply Map.equal_of_apply_eq
  intro d point
  let original := (encode site domain body X).apply point
  let drawn := (rawChange site domain body (P f).graph).value.apply original
  let target := (rawChange site domain body f).value.apply original
  exact (congrArg (fun cube => (decode site domain body Y).apply
      ((rawMotion site domain body motion f).apply cube))
      (encodeMap_decodeMap (Lo site domain (P f).apex) (Hi site domain body (P f).apex) drawn)).trans
    ((congrArg (decode site domain body Y).apply
      (congrArg (fun map => map.apply original) (raw_graph site domain body motion f))).trans
      ((decode site domain body Y).natural target CubeSub.weaken).symm)

end Compact

/-- The actual small Π has whole exterior motion when its argument is
    a fixed external display over the natural site profile and the
    recursive body has whole motion over the genuine opened site. -/
def piMotions : Motions (pi (lower site domain) (upper site domain body) (cartesian site domain)) where
  value := compactMotion site domain body motion
  projects _ := Map.equal_of_apply_eq fun _ => rfl
  lower := compact_lower site domain body motion
  upper := compact_upper site domain body motion
  graph := compact_graph site domain body motion

/-- Encoding the moved compact product returns the assembled whole
    section evaluated at all the original external slots. -/
theorem piMotions_reads {X Y : C.Obj} (f : C.Hom X Y) :
    ((piMotions site domain body motion).value f).thenMap
      (applyPaths (encodeMap ((lower site domain).family Y).family ((upper site domain body).family Y).family)) =
      (encodeMap ((lower site domain).family (P f).apex).family ((upper site domain body).family (P f).apex).family).thenMap
        (rawMotion site domain body motion f) :=
  Map.equal_of_apply_eq fun _ => encodeMap_decodeMap _ _ _

end Native

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  {scope : Scope.{u}} (site : Site P scope) (domain : Fibrant.{u+1,u} scope.base)
  (body : Endpoint (opened site domain).input) (motion : Motions body)

abbrev moveSection {X Y : C.Obj} (f : C.Hom X Y) :=
  @Native.moveSection B C carrier P scope (Frame.ofSite site) domain body motion X Y f

abbrev rawMotion {X Y : C.Obj} (f : C.Hom X Y) := Native.rawMotion (Frame.ofSite site) domain body motion f

abbrev piMotions := Native.piMotions (Frame.ofSite site) domain body motion

abbrev piMotions_reads {X Y : C.Obj} (f : C.Hom X Y) := Native.piMotions_reads (Frame.ofSite site) domain body motion f

/-- The actual interpreted external product inherits this motion and the
    original chosen native code, without a path-apex equality premise. -/
def productMotions {host : Host.{u}} {site : Site P scope} {domain : Fibrant.{u+1,u} scope.base}
    {token : Nat} {source : RawTerm} (external : host.external.type scope.base token = some domain)
    (body : Meaning host (opened site domain) source) (motion : Motions body.endpoint) :
    Motions (product external body).endpoint :=
  (product_endpoint external body).symm ▸ piMotions site domain body.endpoint motion


end
end NatCubical.Glue.Sections.SignatureNativePrefixExternalPiMotions
