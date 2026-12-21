import CubicalSignatureNativeJointRefinementConnector
import CubicalPresheafSigmaBaseChange

namespace NatCubical.Glue.Sections.SignatureNativeSameCarrierConnector

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeJointMappingPathFactorization (Pair Apex joint pairIndex pairLeft pairRight)
open SignatureNativeJointRefinementConnector (left right restrictedJointKan left_uniform)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers)

universe u

noncomputable section

variable {E P Q : Context.{u}} (matching : Map E P) (index : Map P Q)

abbrev step := FamilyMap.identityFamily matching
abbrev Endpoints := Pair
  (leftBase := Map.identityMap P) (leftOver := matching) (rightBase := Map.identityMap P) (rightOver := matching)
abbrev endpointIndex :=
  pairIndex (leftBase := Map.identityMap P) (leftOver := matching) (rightBase := Map.identityMap P) (rightOver := matching)

private abbrev endpointLeft : FamilyMap (endpointIndex matching) matching (Map.identityMap P) :=
  pairLeft (leftBase := Map.identityMap P) (leftOver := matching) (rightBase := Map.identityMap P) (rightOver := matching)
private abbrev endpointRight : FamilyMap (endpointIndex matching) matching (Map.identityMap P) :=
  pairRight (leftBase := Map.identityMap P) (leftOver := matching) (rightBase := Map.identityMap P) (rightOver := matching)

abbrev absolute := matching.thenMap index
abbrev endOver := (endpointIndex matching).thenMap index

private abbrev leftFamily : FamilyMap (endOver matching index) (absolute matching index) (Map.identityMap Q) :=
  DependentSum.changeFamily (FamilyMap.identityFamily index) (endpointLeft matching)
private abbrev rightFamily : FamilyMap (endOver matching index) (absolute matching index) (Map.identityMap Q) :=
  DependentSum.changeFamily (FamilyMap.identityFamily index) (endpointRight matching)

private theorem endpoints_same {d : Nat} (p : (Endpoints matching).At d) :
    matching.apply ((leftFamily matching index).value.apply p) = matching.apply ((rightFamily matching index).value.apply p) :=
  ((endpointLeft matching).over p).trans ((endpointRight matching).over p).symm

private theorem same_box {d : Nat} (box : Box (endOver matching index) d) :
    (DependentSum.projectsFirst index matching).mapBox ((leftFamily matching index).mapBox box) =
      (DependentSum.projectsFirst index matching).mapBox ((rightFamily matching index).mapBox box) :=
  Box.ext_components rfl rfl (endpoints_same matching index box.cap)
    (fun sub active _ => endpoints_same matching index (box.side.value sub active))

private theorem end_ext {d : Nat} {first next : (Endpoints matching).At d}
    (onLeft : (leftFamily matching index).value.apply first = (leftFamily matching index).value.apply next)
    (onRight : (rightFamily matching index).value.apply first = (rightFamily matching index).value.apply next) :
    first = next :=
  Subtype.ext (Prod.ext
    (Subtype.ext (Prod.ext onRight (first.val.1.property.trans
      ((congrArg matching.apply onRight).trans next.val.1.property.symm))))
    (Subtype.ext (Prod.ext onLeft (first.val.2.property.trans
      ((congrArg matching.apply onLeft).trans next.val.2.property.symm)))))

variable (origin next : Kan Cofibrations.original (absolute matching index)) (common : Kan Cofibrations.original index)
  (originPres : (DependentSum.projectsFirst index matching).Preserves origin common)
  (nextPres : (DependentSum.projectsFirst index matching).Preserves next common)

private abbrev chosenLeft {d : Nat} (box : Box (endOver matching index) d) (allowed : Cofibrations.original.allows box.extent) :=
  origin.compose ((leftFamily matching index).mapBox box) allowed
private abbrev chosenRight {d : Nat} (box : Box (endOver matching index) d) (allowed : Cofibrations.original.allows box.extent) :=
  next.compose ((rightFamily matching index).mapBox box) allowed

include originPres nextPres in
private theorem matching_value {d : Nat} (box : Box (endOver matching index) d)
    (allowed : Cofibrations.original.allows box.extent) :
    matching.apply (chosenLeft matching index origin box allowed) =
      matching.apply (chosenRight matching index next box allowed) :=
  (originPres ((leftFamily matching index).mapBox box) allowed).trans
    ((common.compose_equal (same_box matching index box) allowed allowed).trans
      (nextPres ((rightFamily matching index).mapBox box) allowed).symm)

private def output {d : Nat} (box : Box (endOver matching index) d)
    (allowed : Cofibrations.original.allows box.extent) : (Endpoints matching).At d :=
  ⟨(⟨(chosenRight matching index next box allowed, matching.apply (chosenLeft matching index origin box allowed)),
    matching_value matching index origin next common originPres nextPres box allowed⟩,
    ⟨(chosenLeft matching index origin box allowed, matching.apply (chosenLeft matching index origin box allowed)), rfl⟩), rfl⟩

/-- Two possibly different chosen ambient operations on the same
    physical carrier can be paired whenever both preserve the common
    operation on its full matching coordinates. -/
def endpointKan : Kan Cofibrations.original (endOver matching index) where
  compose := output matching index origin next common originPres nextPres
  atUpper box allowed := (origin.atUpper ((leftFamily matching index).mapBox box) allowed).trans
    ((leftFamily matching index).mapBox_upper box).symm
  natural box allowed sub := end_ext matching index
    (((leftFamily matching index).value.natural _ sub).symm.trans
      ((origin.natural ((leftFamily matching index).mapBox box) allowed sub).trans
        (origin.compose_equal ((leftFamily matching index).mapBox_pull box sub) _ _)))
    (((rightFamily matching index).value.natural _ sub).symm.trans
      ((next.natural ((rightFamily matching index).mapBox box) allowed sub).trans
        (next.compose_equal ((rightFamily matching index).mapBox_pull box sub) _ _)))
  full box allowed active := end_ext matching index
    ((origin.full ((leftFamily matching index).mapBox box) allowed active).trans
      ((leftFamily matching index).value.natural _ (CubeSub.close true)))
    ((next.full ((rightFamily matching index).mapBox box) allowed active).trans
      ((rightFamily matching index).value.natural _ (CubeSub.close true)))

abbrev Carrier := Apex (step matching)
abbrev towardPair : Map (Carrier matching) (Endpoints matching) := joint (step matching) (step matching)
abbrev projects := (towardPair matching).thenMap (endOver matching index)

private abbrev leftLeg : FamilyMap (projects matching index) (absolute matching index) (Map.identityMap Q) :=
  (DependentSum.projectsFirst (endOver matching index) (towardPair matching)).thenFamily (leftFamily matching index)
private abbrev rightLeg : FamilyMap (projects matching index) (absolute matching index) (Map.identityMap Q) :=
  (DependentSum.projectsFirst (endOver matching index) (towardPair matching)).thenFamily (rightFamily matching index)

abbrev lower := leftLeg matching index
abbrev upper := rightLeg matching index

variable (relative : Kan Cofibrations.original matching)

private def relativeKan : Kan Cofibrations.original (towardPair matching) :=
  restrictedJointKan (step matching) relative

/-- A relative path over the fixed matching pair combines the two
    absolute choices without identifying them. -/
def chosen : Kan Cofibrations.original (projects matching index) :=
  DependentSum.composedKan (endpointKan matching index origin next common originPres nextPres) (relativeKan matching relative)

theorem lower_preserves :
    (lower matching index).Preserves (chosen matching index origin next common originPres nextPres relative) origin :=
  FamilyMap.Preserves.thenFamily (DependentSum.projectsFirst_preserves
    (endpointKan matching index origin next common originPres nextPres) (relativeKan matching relative)) (fun _ _ => rfl)

theorem upper_preserves :
    (upper matching index).Preserves (chosen matching index origin next common originPres nextPres relative) next :=
  FamilyMap.Preserves.thenFamily (DependentSum.projectsFirst_preserves
    (endpointKan matching index origin next common originPres nextPres) (relativeKan matching relative)) (fun _ _ => rfl)

/-- Restricting to the first endpoint remains a uniform marked leg,
    independently of the two absolute Kan choices. -/
def lower_uniform : UniformFillers (over := (lower matching index).value) Cofibrations.original :=
  left_uniform (step matching) relative

theorem both_match :
    (lower matching index).value.thenMap matching = (upper matching index).value.thenMap matching :=
  Map.equal_of_apply_eq fun p => endpoints_same matching index ((towardPair matching).apply p)

end
end NatCubical.Glue.Sections.SignatureNativeSameCarrierConnector
