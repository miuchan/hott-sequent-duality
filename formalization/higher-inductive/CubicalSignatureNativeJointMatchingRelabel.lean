import CubicalSignatureNativeJointMappingPathFactorization

namespace NatCubical.Glue.Sections.SignatureNativeJointMatchingRelabel

open SignatureIdentityCompiler (Context)
open BoundSides (CubeSub)
open SignatureNativeJointMappingPathFactorization (Pair originalJoint)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CubicalMaps (Iso)

universe u

noncomputable section

section Transfer

variable {E₀ E₁ P₀ P₁ : Context.{u}} {match₀ : Map E₀ P₀} {match₁ : Map E₁ P₁}
  (source : Iso E₀ E₁) (base : Iso P₀ P₁) (square : match₀.thenMap base.forward = source.forward.thenMap match₁)

private def backwardMap : FamilyMap match₁ match₀ base.backward where
  value := source.backward
  over point := (base.backward_forward (match₀.apply (source.backward.apply point))).symm.trans
    ((congrArg base.backward.apply (congrArg (fun map => map.apply (source.backward.apply point)) square)).trans
      (congrArg (fun q => base.backward.apply (match₁.apply q)) (source.forward_backward point)))

private def inverseLift : (backwardMap source base square).Lift where
  lift _ point _ := source.forward.apply point
  lift_parameter parameter point reads :=
    (congrArg (fun map => map.apply point) square).symm.trans
      ((congrArg base.forward.apply reads).trans (base.forward_backward parameter))
  lift_value _ point _ := source.backward_forward point
  ext := by
    intro d first next _ reads
    exact (source.forward_backward first).symm.trans ((congrArg source.forward.apply reads).trans (source.forward_backward next))

/-- Transport a relative Kan operation through exact isomorphisms of
    both the source and the entire matching target. -/
def transferKan (kan : Kan Cofibrations.original match₀) : Kan Cofibrations.original match₁ :=
  (inverseLift source base square).liftKan kan

section Lines

variable {N : Context.{u}} (name : Map N E₀)
  (line : RelativeMapHomotopy ((name.thenMap source.forward).thenMap match₁) match₁)

/-- Read the whole lexical path in the original physical joint fibre,
    keeping its named parameter and each exterior substitution. -/
def pullLine : RelativeMapHomotopy (name.thenMap match₀) match₀ where
  line point := source.backward.apply (line.line point)
  natural point sub := (source.backward.natural (line.line point) sub.lift).trans
    (congrArg source.backward.apply (line.natural point sub))
  lineAt point := ((backwardMap source base square).over (line.line point)).trans
    ((congrArg base.backward.apply (line.lineAt point)).trans
      ((base.backward.natural _ CubeSub.weaken).symm.trans
        (congrArg (fun value => P₀.restrict value CubeSub.weaken)
          ((congrArg base.backward.apply (congrArg (fun map : Map E₀ P₁ => map.apply (name.apply point)) square)).symm.trans
            (base.backward_forward _)))))

theorem pullLine_end (side : Bool) :
    ((pullLine source base square name line).atEnd side).value = (line.atEnd side).value.thenMap source.backward :=
  Map.equal_of_apply_eq fun point => source.backward.natural (line.line point) (CubeSub.close side)

theorem pullLine_start (starts : (line.atEnd false).value = name.thenMap source.forward) :
    ((pullLine source base square name line).atEnd false).value = name :=
  (pullLine_end source base square name line false).trans
    ((congrArg (fun ends => ends.thenMap source.backward) starts).trans
      (Map.equal_of_apply_eq fun point => source.backward_forward (name.apply point)))

end Lines

end Transfer

section Pair

variable {Q L₀ L₁ R₀ R₁ A B : Context.{u}} {leftBase : Map Q A} {rightBase : Map Q B}
  {leftOver₀ : Map L₀ A} {rightOver₀ : Map R₀ B} {leftOver₁ : Map L₁ A} {rightOver₁ : Map R₁ B}

private def changePair (leftBase : Map Q A) (rightBase : Map Q B)
    (left : FamilyMap leftOver₀ leftOver₁ (Map.identityMap A))
    (right : FamilyMap rightOver₀ rightOver₁ (Map.identityMap B)) :
    Map (Pair (leftBase := leftBase) (rightBase := rightBase) (leftOver := leftOver₀) (rightOver := rightOver₀))
      (Pair (leftBase := leftBase) (rightBase := rightBase) (leftOver := leftOver₁) (rightOver := rightOver₁)) where
  apply point := ⟨(⟨(right.value.apply point.val.1.val.1, point.val.1.val.2),
      point.val.1.property.trans (right.over point.val.1.val.1).symm⟩,
    ⟨(left.value.apply point.val.2.val.1, point.val.2.val.2), point.val.2.property.trans (left.over point.val.2.val.1).symm⟩),
    point.property⟩
  natural point sub := Subtype.ext (Prod.ext (Subtype.ext (Prod.ext (right.value.natural point.val.1.val.1 sub) rfl))
    (Subtype.ext (Prod.ext (left.value.natural point.val.2.val.1 sub) rfl)))

private theorem inverse_over {S T X : Context.{u}} {old : Map S X} {next : Map T X}
    (iso : Iso S T) (over : iso.forward.thenMap next = old) : iso.backward.thenMap old = next :=
  Map.equal_of_apply_eq fun point =>
    (congrArg (fun map => map.apply (iso.backward.apply point)) over).symm.trans (congrArg next.apply (iso.forward_backward point))

variable (left : Iso L₀ L₁) (right : Iso R₀ R₁)
  (leftReads : left.forward.thenMap leftOver₁ = leftOver₀) (rightReads : right.forward.thenMap rightOver₁ = rightOver₀)

private abbrev leftForward : FamilyMap leftOver₀ leftOver₁ (Map.identityMap A) :=
  ⟨left.forward, fun point => congrArg (fun map => map.apply point) leftReads⟩
private abbrev rightForward : FamilyMap rightOver₀ rightOver₁ (Map.identityMap B) :=
  ⟨right.forward, fun point => congrArg (fun map => map.apply point) rightReads⟩

/-- Reidentify both displayed outputs of the literal joint request,
    retaining its common source parameter. -/
def pairIso (leftBase : Map Q A) (rightBase : Map Q B) :
    Iso (Pair (leftBase := leftBase) (rightBase := rightBase) (leftOver := leftOver₀) (rightOver := rightOver₀))
      (Pair (leftBase := leftBase) (rightBase := rightBase) (leftOver := leftOver₁) (rightOver := rightOver₁)) where
  forward := changePair leftBase rightBase (leftForward left leftReads) (rightForward right rightReads)
  backward := changePair leftBase rightBase ⟨left.backward, fun point => congrArg (fun map => map.apply point) (inverse_over left leftReads)⟩
    ⟨right.backward, fun point => congrArg (fun map => map.apply point) (inverse_over right rightReads)⟩
  backward_forward point := Subtype.ext (Prod.ext
    (Subtype.ext (Prod.ext (right.backward_forward point.val.1.val.1) rfl))
    (Subtype.ext (Prod.ext (left.backward_forward point.val.2.val.1) rfl)))
  forward_backward point := Subtype.ext (Prod.ext
    (Subtype.ext (Prod.ext (right.forward_backward point.val.1.val.1) rfl))
    (Subtype.ext (Prod.ext (left.forward_backward point.val.2.val.1) rfl)))

variable {E₀ E₁ : Context.{u}} {over₀ : Map E₀ Q} {over₁ : Map E₁ Q}
  (source : Iso E₀ E₁) (sourceReads : source.forward.thenMap over₁ = over₀)
  (left₀ : FamilyMap over₀ leftOver₀ leftBase) (right₀ : FamilyMap over₀ rightOver₀ rightBase)
  (left₁ : FamilyMap over₁ leftOver₁ leftBase) (right₁ : FamilyMap over₁ rightOver₁ rightBase)
  (leftLeg : left₀.value.thenMap left.forward = source.forward.thenMap left₁.value)
  (rightLeg : right₀.value.thenMap right.forward = source.forward.thenMap right₁.value)

include sourceReads leftLeg rightLeg in
theorem joint_reads : (originalJoint left₀ right₀).thenMap (pairIso left right leftReads rightReads leftBase rightBase).forward = source.forward.thenMap (originalJoint left₁ right₁) :=
  Map.equal_of_apply_eq fun point => Subtype.ext (Prod.ext
    (Subtype.ext (Prod.ext (congrArg (fun map => map.apply point) rightLeg) (congrArg (fun map => map.apply point) sourceReads).symm))
    (Subtype.ext (Prod.ext (congrArg (fun map => map.apply point) leftLeg) (congrArg (fun map => map.apply point) sourceReads).symm)))

/-- Pass a chosen joint Kan operation through the actual three
    displayed cube charts, with both strict leg equations supplied. -/
def transferJointKan (kan : Kan Cofibrations.original (originalJoint left₀ right₀)) :
    Kan Cofibrations.original (originalJoint left₁ right₁) :=
  transferKan source (pairIso left right leftReads rightReads leftBase rightBase)
    (joint_reads left right leftReads rightReads source sourceReads left₀ right₀ left₁ right₁ leftLeg rightLeg) kan

end Pair
end
end NatCubical.Glue.Sections.SignatureNativeJointMatchingRelabel
