import CubicalSignatureNativePrefixGuardedEndpointPaths
import CubicalSignatureNativeGuardedCellCorners
import CubicalSignatureNativePrefixUniverseModels
import CubicalSignatureExternalBranchTransport

namespace NatCubical.Glue.Sections.SignatureNativePrefixGuardedEndpoints

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape Morphism)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixCodeLineEndpointPaths (interpretedArrow)
open SignatureNativePrefixEndpointTotals (Motions projection)
open SignatureNativePrefixUniverseModels (matchingTarget matchingMap)
open SignatureNativeGuardedCellFilling (faceContext inclusion extend extend_over extend_on_face)
open SignatureNativeGuardedCellCorners
  (fixedChoices fixedRequest fixedContracted choiceProjection choiceUniform readChoice choice_whole choice_guard corner precompose onePoint)
open SignatureAlgebraMapCubes (Parameters)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.ExternalBranchTransport (ChoiceIso)
open SignatureNativeMixedPrefixes (Prefix)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)
open BrownDenominators (UniformFillers ContractedFibres)
open OperationalHypercovers (Cocycle)

universe u x y

noncomputable section

section Zero

variable {S T V : Context.{u}} (face : CofibrantParameterFace Cofibrations.original S)
  (matchMap : Map T V) (request : Map S V) (wall : Map (faceContext face) T)
  (fits : wall.thenMap matchMap = (inclusion face).thenMap request)

/-- A map on the original input preserving the requested entire value and
    the specified guard. -/
structure FixedValue where
  value : Map S T
  over : value.thenMap matchMap = request
  boundary : (inclusion face).thenMap value = wall

private theorem zero_unique {d : Nat} (one next : (representable 0).At d) : one = next := by
  induction one using Quot.ind with
  | mk one =>
    induction next using Quot.ind with
    | mk next => exact congrArg (Quot.mk _) (funext fun axis => axis.elim0)

def zeroClock (S : Context.{u}) : Map S (Parameters S 0) where
  apply point := (point, Quot.mk _ Fin.elim0)
  natural _ _ := Prod.ext rfl (zero_unique _ _)

private theorem clock_forget : (SignatureAlgebraMapCubes.forget S 0).thenMap (zeroClock S) = Map.identityMap _ :=
  Map.equal_of_apply_eq fun _ => Prod.ext rfl (zero_unique _ _)

/-- The literal all-rank lift space has ordinary guarded maps exactly
    at its vertices. The two maps retain the whole original arity. -/
def zeroChoice : ChoiceIso ((fixedChoices face matchMap request wall fits).At 0) (FixedValue face matchMap request wall) where
  forward chosen :=
    let condition := fixedRequest face matchMap request wall fits
    let named := readChoice face matchMap condition chosen
    ⟨(zeroClock S).thenMap named,
      congrArg (zeroClock S).thenMap (choice_whole face matchMap condition chosen),
      congrArg (zeroClock (faceContext face)).thenMap (choice_guard face matchMap condition chosen)⟩
  backward picked :=
    ⟨(PUnit.unit, (SignatureAlgebraMapCubes.forget S 0).thenMap picked.value), Subtype.ext (Prod.ext
      (congrArg (SignatureAlgebraMapCubes.forget S 0).thenMap picked.over)
      (congrArg (SignatureAlgebraMapCubes.forget (faceContext face) 0).thenMap picked.boundary))⟩
  back_forward chosen := Subtype.ext (Prod.ext (by cases chosen.val.1; rfl)
    (congrArg (fun map => map.thenMap chosen.val.2) clock_forget))
  forward_back picked := by cases picked; rfl

end Zero

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  {D : Shape P} {entry : Endpoint D} {motion : Motions entry}
  {rule : Rule entry motion}

section Leg

variable {X : C.Obj} (target : Model rule) (old : C.Hom X target.old)

private abbrev input := rule.input.space X
private abbrev face := rule.originalArity.face X

abbrev legMap := matchingMap (interpretedArrow entry old)

private abbrev result := (rule.result.map X)

abbrev pulledValue := (rule.input.change old).thenMap target.value

theorem pulled_index :
    (result (rule := rule) (X := X)).thenMap (D.change old) =
      (pulledValue target old).thenMap (entry.family target.old).family.projection :=
  (rule.result.natural old).trans (congrArg (rule.input.change old).thenMap target.over.symm)

theorem pulled_guard :
    (rule.boundary.map X).thenMap (entry.change old).value =
      (rule.includeGuard.map X).thenMap (pulledValue target old) :=
  (rule.boundary.natural old).trans
    ((congrArg (rule.guard.change old).thenMap target.onBoundary.symm).trans
      (congrArg (fun move => move.thenMap target.value) (rule.includeGuard.natural old).symm))

/-- Request both the source index and the pulled target cell. -/
def legRequest : Map (input (rule := rule) (X := X)) (matchingTarget (interpretedArrow entry old)) where
  apply point := ⟨((pulledValue target old).apply point, (result (rule := rule) (X := X)).apply point),
    congrArg (fun map => map.apply point) (pulled_index target old)⟩
  natural point sub := Subtype.ext (Prod.ext ((pulledValue target old).natural point sub)
    ((result (rule := rule) (X := X)).natural point sub))

theorem leg_wall :
    (rule.boundary.map X).thenMap (legMap target old) = (inclusion (face (rule := rule) (X := X))).thenMap (legRequest target old) :=
  Map.equal_of_apply_eq fun point => Subtype.ext (Prod.ext
    (congrArg (fun map => map.apply point) (pulled_guard target old))
    (congrArg (fun (map : Morphism rule.guard D) => (map.map X).apply point) rule.describes))

variable (uniform : UniformFillers (over := legMap target old) Cofibrations.original)

private abbrev liftedValue :=
  extend (face (rule := rule) (X := X)) uniform (legRequest target old) (rule.boundary.map X) (leg_wall target old)

private theorem lifted_reads :
    (liftedValue target old uniform).thenMap (legMap target old) = legRequest target old :=
  extend_over _ _ _ _ _

/-- The earlier arrow admits a strict lift of an actual guarded model
    if its evaluated result matching map has original-face lifts. -/
def liftModel : Model rule where
  old := X
  value := liftedValue target old uniform
  over := Map.equal_of_apply_eq fun point =>
    congrArg (fun value => value.val.2) (congrArg (fun map => map.apply point) (lifted_reads target old uniform))
  onBoundary := extend_on_face _ _ _ _ _

def liftArrow : Arrow (liftModel target old uniform) target where
  old := old
  preserves := Map.equal_of_apply_eq fun point =>
    congrArg (fun value => value.val.1) (congrArg (fun map => map.apply point) (lifted_reads target old uniform))

end Leg

section Roof

variable {old : Prefix B} {D : Shape old.paths} {entry : Endpoint D} {motion : Motions entry}
  {rule : Rule entry motion} (source target : Model rule)

abbrev EarlierRoof := Cocycle (D := old.models) old.Marked source.old target.old
abbrev GuardedRoof := Cocycle (D := category rule) (fun {_ _} move => old.Marked move.old) source target

def forgetRoof (roof : GuardedRoof source target) : EarlierRoof source target :=
  ⟨roof.apex.old, roof.left.old, roof.right.old, roof.cover⟩

def forgetRefinement {first next : GuardedRoof source target}
    (move : Cocycle.Refinement (D := category rule) (fun {_ _} arrow => old.Marked arrow.old) first next) :
    Cocycle.Refinement old.Marked (forgetRoof source target first) (forgetRoof source target next) :=
  ⟨move.value.old, congrArg Arrow.old move.left, congrArg Arrow.old move.right⟩

/-- The comparison sends the actual strict guarded roof and each strict
    refinement to their original earlier roof and triangles. -/
def roofFunctor :
    Functor (Cocycle.category (D := category rule) (fun {_ _} move => old.Marked move.old) source target)
      (Cocycle.category (D := old.models) old.Marked source.old target.old) where
  obj := forgetRoof source target
  map := forgetRefinement source target
  map_id _ := rfl
  map_comp _ _ := rfl

variable (roof : EarlierRoof source target)

private abbrev S := rule.input.space roof.apex
private abbrev U := (entry.family roof.apex).family.total
private abbrev faceAt := rule.originalArity.face roof.apex

abbrev leftTarget := matchingTarget (interpretedArrow entry roof.left)
abbrev rightTarget := matchingTarget (interpretedArrow entry roof.right)

private def leftIndex : Map (leftTarget source target roof) (D.space roof.apex) :=
  ⟨fun point => point.val.2, fun _ _ => rfl⟩

private def rightIndex : Map (rightTarget source target roof) (D.space roof.apex) :=
  ⟨fun point => point.val.2, fun _ _ => rfl⟩

/-- Both legs of the roof request one and the same computed result index. -/
abbrev JointTarget := (rightIndex source target roof).pullback (leftIndex source target roof)

def jointMap : Map (U source target roof) (JointTarget source target roof) where
  apply value := ⟨((legMap source roof.left).apply value, (legMap target roof.right).apply value), rfl⟩
  natural value sub := Subtype.ext (Prod.ext ((legMap source roof.left).natural value sub)
    ((legMap target roof.right).natural value sub))

def jointRequest : Map (S source target roof) (JointTarget source target roof) where
  apply point := ⟨((legRequest source roof.left).apply point, (legRequest target roof.right).apply point), rfl⟩
  natural point sub := Subtype.ext (Prod.ext ((legRequest source roof.left).natural point sub)
    ((legRequest target roof.right).natural point sub))

theorem joint_wall :
    (rule.boundary.map roof.apex).thenMap (jointMap source target roof) =
      (inclusion (faceAt source target roof)).thenMap (jointRequest source target roof) :=
  Map.equal_of_apply_eq fun point => Subtype.ext (Prod.ext
    (congrArg (fun map => map.apply point) (leg_wall source roof.left))
    (congrArg (fun map => map.apply point) (leg_wall target roof.right)))

abbrev Choices :=
  fixedChoices (faceAt source target roof) (jointMap source target roof) (jointRequest source target roof)
    (rule.boundary.map roof.apex) (joint_wall source target roof)

/-- An actual value on the fixed earlier apex that gives both strict legs. -/
structure Apex where
  value : Map (S source target roof) (U source target roof)
  index : value.thenMap (entry.family roof.apex).family.projection = rule.result.map roof.apex
  boundary : (rule.includeGuard.map roof.apex).thenMap value = rule.boundary.map roof.apex
  left : value.thenMap (entry.change roof.left).value = pulledValue source roof.left
  right : value.thenMap (entry.change roof.right).value = pulledValue target roof.right

namespace Apex

variable {source target roof} (apex : Apex source target roof)

def model : Model rule :=
  ⟨roof.apex, apex.value, apex.index, apex.boundary⟩

def strictRoof : GuardedRoof source target :=
  ⟨apex.model, ⟨roof.left, apex.left⟩, ⟨roof.right, apex.right⟩, roof.cover⟩

theorem strictRoof_earlier : forgetRoof source target apex.strictRoof = roof :=
  rfl

def fromStrict (lifted : GuardedRoof source target) : Apex source target (forgetRoof source target lifted) :=
  ⟨lifted.apex.value, lifted.apex.over, lifted.apex.onBoundary, lifted.left.preserves, lifted.right.preserves⟩

theorem strictRoof_fromStrict (lifted : GuardedRoof source target) :
    (fromStrict lifted).strictRoof = lifted := by
  cases lifted
  rfl

theorem fromStrict_strictRoof : fromStrict apex.strictRoof = apex := by
  cases apex
  rfl

end Apex

private def valueApex : ChoiceIso (FixedValue (faceAt source target roof)
    (jointMap source target roof) (jointRequest source target roof) (rule.boundary.map roof.apex)) (Apex source target roof) where
  forward picked := ⟨picked.value,
    Map.equal_of_apply_eq fun point => congrArg (fun pair => pair.val.1.val.2)
      (congrArg (fun map => map.apply point) picked.over),
    picked.boundary,
    Map.equal_of_apply_eq fun point => congrArg (fun pair => pair.val.1.val.1)
      (congrArg (fun map => map.apply point) picked.over),
    Map.equal_of_apply_eq fun point => congrArg (fun pair => pair.val.2.val.1)
      (congrArg (fun map => map.apply point) picked.over)⟩
  backward apex := ⟨apex.value, Map.equal_of_apply_eq fun point => Subtype.ext (Prod.ext
    (Subtype.ext (Prod.ext (congrArg (fun map => map.apply point) apex.left)
      (congrArg (fun map => map.apply point) apex.index)))
    (Subtype.ext (Prod.ext (congrArg (fun map => map.apply point) apex.right)
      (congrArg (fun map => map.apply point) apex.index)))), apex.boundary⟩
  back_forward picked := by cases picked; rfl
  forward_back apex := by cases apex; rfl

/-- A vertex of the literal contracted space is exactly a guarded apex
    yielding the two specified earlier legs, with the original boundary. -/
def choiceApex : ChoiceIso ((Choices source target roof).At 0) (Apex source target roof) :=
  let vertex := zeroChoice (faceAt source target roof) (jointMap source target roof) (jointRequest source target roof)
    (rule.boundary.map roof.apex) (joint_wall source target roof)
  let lifted := valueApex source target roof
  ⟨fun choice => lifted.forward (vertex.forward choice), fun roof => vertex.backward (lifted.backward roof),
    fun choice => (congrArg vertex.backward (lifted.back_forward (vertex.forward choice))).trans (vertex.back_forward choice),
    fun roof => (congrArg lifted.forward (vertex.forward_back (lifted.backward roof))).trans (lifted.forward_back roof)⟩

/-- The rank-zero fibre is identified with actual strict roofs whose
    projection is the prescribed earlier roof. Both directions are exact. -/
def strictFibre : ChoiceIso ((Choices source target roof).At 0)
    {lifted : GuardedRoof source target // forgetRoof source target lifted = roof} where
  forward value :=
    let apex := (choiceApex source target roof).forward value
    ⟨apex.strictRoof, apex.strictRoof_earlier⟩
  backward lifted := (choiceApex source target roof).backward (lifted.property ▸ Apex.fromStrict lifted.val)
  back_forward value :=
    (congrArg (choiceApex source target roof).backward
      (Apex.fromStrict_strictRoof ((choiceApex source target roof).forward value))).trans
      ((choiceApex source target roof).back_forward value)
  forward_back lifted := by
    rcases lifted with ⟨lifted, same⟩
    cases same
    apply Subtype.ext
    exact (congrArg Apex.strictRoof ((choiceApex source target (forgetRoof source target lifted)).forward_back
      (Apex.fromStrict lifted))).trans (Apex.strictRoof_fromStrict lifted)

private abbrev condition := fixedRequest (faceAt source target roof) (jointMap source target roof)
  (jointRequest source target roof) (rule.boundary.map roof.apex) (joint_wall source target roof)

variable (uniform : UniformFillers (over := jointMap source target roof) Cofibrations.original)

/-- The fixed-roof lift presheaf has uniform original-face lifts of every
    rank, with both of its original legs held fixed. -/
def choicesUniform : UniformFillers (over := choiceProjection (faceAt source target roof)
    (jointMap source target roof) (condition source target roof)) Cofibrations.original :=
  choiceUniform (faceAt source target roof) (jointMap source target roof) (condition source target roof) uniform

def choicesContracted : ContractedFibres (choiceProjection (faceAt source target roof)
    (jointMap source target roof) (condition source target roof)) :=
  fixedContracted (faceAt source target roof) (jointMap source target roof) (jointRequest source target roof)
    (rule.boundary.map roof.apex) (joint_wall source target roof) uniform

def chosenStrictRoof : GuardedRoof source target :=
  ((choiceApex source target roof).forward ((choicesContracted source target roof uniform).centre.apply (d := 0) PUnit.unit)).strictRoof

theorem chosenStrictRoof_earlier :
    forgetRoof source target (chosenStrictRoof source target roof uniform) = roof :=
  Apex.strictRoof_earlier _


end Roof

section Refine

variable {old : Prefix B} {D : Shape old.paths} {entry : Endpoint D} {motion : Motions entry}
  {rule : Rule entry motion} {source target : Model rule}
  {first : EarlierRoof source target} (next : GuardedRoof source target)
  (ref : Cocycle.Refinement old.Marked first (forgetRoof source target next))
  (uniform : UniformFillers (over := legMap next.apex ref.value) Cofibrations.original)

private abbrev arrow := liftArrow next.apex ref.value uniform

/-- A uniform matching map at an actual refinement of earlier roofs
    supplies a strictly guarded refinement with precisely that source. -/
def refineSource : GuardedRoof source target where
  apex := liftModel next.apex ref.value uniform
  left := (arrow next ref uniform).thenMap next.left
  right := (arrow next ref uniform).thenMap next.right
  cover := by
    change old.Marked (old.models.thenDo ref.value (forgetRoof source target next).left)
    rw [ref.left]
    exact first.cover

theorem refineSource_earlier : forgetRoof source target (refineSource next ref uniform) = first := by
  have left : old.models.thenDo ref.value next.left.old = first.left := ref.left
  have right : old.models.thenDo ref.value next.right.old = first.right := ref.right
  have both (turnLeft : old.models.Hom first.apex source.old) (turnRight : old.models.Hom first.apex target.old)
      (mark : old.Marked turnLeft) (l : turnLeft = first.left) (r : turnRight = first.right) :
      (⟨first.apex, turnLeft, turnRight, mark⟩ : EarlierRoof source target) = first := by
    cases first
    cases l
    cases r
    rfl
  exact both _ _ _ left right

def refine : Cocycle.Refinement (D := category rule) (fun {_ _} move => old.Marked move.old) (refineSource next ref uniform) next :=
  ⟨arrow next ref uniform, rfl, rfl⟩

theorem refine_reads : (refine next ref uniform).value.old = ref.value :=
  rfl

end Refine

end
end NatCubical.Glue.Sections.SignatureNativePrefixGuardedEndpoints
