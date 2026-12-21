import CubicalSignatureNativeJointPathRefinements

namespace NatCubical.Glue.Sections.SignatureNativeJointPathRefinementMarking

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeJointMappingPathFactorization (Apex forget graph lowerRequest matchLeft LeftMatch)
open SignatureNativeJointPathRefinements (pathChange pathChange_graph)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers)
open CubicalMaps (Iso)

universe u

noncomputable section

section Raw

variable {E₀ E₁ Q₀ Q₁ R B : Context.{u}} {over₀ : Map E₀ Q₀} {over₁ : Map E₁ Q₁}
  {rightOver : Map R B} {rightBase₀ : Map Q₀ B} {rightBase₁ : Map Q₁ B} {base : Map Q₀ Q₁}
  (rightBaseEq : base.thenMap rightBase₁ = rightBase₀)
  (right₀ : FamilyMap over₀ rightOver rightBase₀) (right₁ : FamilyMap over₁ rightOver rightBase₁)
  (refinement : FamilyMap over₀ over₁ base)
  (rightEq : refinement.value.thenMap right₁.value = right₀.value)

abbrev pathProject (right : FamilyMap over₀ rightOver rightBase₀) := (forget right).thenMap over₀

/-- The original source parameter of a pushed refinement is unchanged
    except for the original base map; its right trajectory is retained. -/
def familyChange : FamilyMap (pathProject right₀) (pathProject right₁) base where
  value := pathChange rightBaseEq right₀ right₁ refinement rightEq
  over point := refinement.over point.val.1

/-- The path matching request forgets the attached right trajectory
    and keeps both original coordinates of the refinement. -/
def request : Map (LeftMatch (leftBase := base) (leftOver := pathProject right₁))
    (LeftMatch (leftBase := base) (leftOver := over₁)) where
  apply point := ⟨(point.val.1.val.1, point.val.2), point.property⟩
  natural _ _ := rfl

abbrev Literal := (matchLeft refinement).pullback (request right₁)

include rightBaseEq rightEq in
private theorem lower_read :
    refinement.value.thenMap (lowerRequest right₁) = lowerRequest right₀ := by
  apply Map.equal_of_apply_eq
  intro d point
  exact Subtype.ext (Prod.ext (congrArg (fun map => map.apply point) rightEq)
    (congrArg (fun q => B.restrict q CubeSub.weaken)
      ((congrArg rightBase₁.apply (refinement.over point)).trans
        (congrArg (fun map => map.apply (over₀.apply point)) rightBaseEq))))

private def originalMember : Map (Apex right₀) (Literal right₁ refinement) where
  apply point := ⟨((matchLeft (familyChange rightBaseEq right₀ right₁ refinement rightEq)).apply point, point.val.1), rfl⟩
  natural point sub := Subtype.ext (Prod.ext
    ((matchLeft (familyChange rightBaseEq right₀ right₁ refinement rightEq)).natural point sub) rfl)

private theorem baseMember {d : Nat} (point : (Literal right₁ refinement).At d) :
    refinement.value.apply point.val.2 = point.val.1.val.1.val.1 :=
  congrArg (fun value => value.val.1) point.property

private def restoredPath : Map (Literal right₁ refinement) (Apex right₀) where
  apply point := ⟨(point.val.2, point.val.1.val.1.val.2),
    point.val.1.val.1.property.trans
      ((congrArg (lowerRequest right₁).apply (baseMember right₁ refinement point).symm).trans
        (congrArg (fun map => map.apply point.val.2) (lower_read rightBaseEq right₀ right₁ refinement rightEq)))⟩
  natural _ _ := rfl

/-- The new relative matching map is the literal pullback of the original
    refinement's matching map, with its right path retained on the nose. -/
def matchingIso : Iso (Apex right₀) (Literal right₁ refinement) where
  forward := originalMember rightBaseEq right₀ right₁ refinement rightEq
  backward := restoredPath rightBaseEq right₀ right₁ refinement rightEq
  backward_forward _ := rfl
  forward_backward point := by
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      apply Prod.ext
      · exact Subtype.ext (Prod.ext (baseMember right₁ refinement point) rfl)
      · exact congrArg (fun value => value.val.2) point.property
    · rfl

/-- No preservation of a chosen composition is needed to transport a
    given uniform mark along this actual path pullback. -/
def pathChange_uniform
    (uniform : UniformFillers (over := matchLeft refinement) Cofibrations.original) :
    UniformFillers (over := matchLeft (familyChange rightBaseEq right₀ right₁ refinement rightEq)) Cofibrations.original :=
  let iso := matchingIso rightBaseEq right₀ right₁ refinement rightEq
  UniformFillers.retract (larger := (matchLeft refinement).pullbackProjection (request right₁))
    { intoDomain := iso.forward
      backDomain := iso.backward
      intoBase := Map.identityMap _
      backBase := Map.identityMap _
      intoSquare _ := rfl
      backSquare point := congrArg (fun value => value.val.1) (iso.forward_backward point)
      domainCancel := iso.backward_forward
      baseCancel _ := rfl }
    (uniform.pullback (request right₁))

private def requestGraph : Map (LeftMatch (leftBase := base) (leftOver := over₁))
    (LeftMatch (leftBase := base) (leftOver := pathProject right₁)) where
  apply point := ⟨((graph right₁).apply point.val.1, point.val.2), point.property⟩
  natural point sub := Subtype.ext (Prod.ext ((graph right₁).natural point.val.1 sub) rfl)

/-- The strict graph is a section of the underlying matching request,
    so the matching mark is also reflected before reification. -/
def pathChange_reflect
    (uniform : UniformFillers (over := matchLeft (familyChange rightBaseEq right₀ right₁ refinement rightEq))
      Cofibrations.original) :
    UniformFillers (over := matchLeft refinement) Cofibrations.original :=
  UniformFillers.retract (larger := matchLeft (familyChange rightBaseEq right₀ right₁ refinement rightEq))
    { intoDomain := graph right₀
      backDomain := forget right₀
      intoBase := requestGraph right₁
      backBase := request right₁
      intoSquare point := Subtype.ext (Prod.ext
        (congrArg (fun map => map.apply point)
          (pathChange_graph rightBaseEq right₀ right₁ refinement rightEq)) rfl)
      backSquare _ := rfl
      domainCancel _ := rfl
      baseCancel _ := rfl }
    uniform

end Raw

section Reification

variable {D₀ D₁ E₀ E₁ Q₀ Q₁ : Context.{u}} {first₀ : Map D₀ Q₀} {first₁ : Map D₁ Q₁}
  {next₀ : Map E₀ Q₀} {next₁ : Map E₁ Q₁} {base : Map Q₀ Q₁}
  (first : FamilyMap first₀ first₁ base) (next : FamilyMap next₀ next₁ base)
  (source : Iso D₀ E₀) (target : Iso D₁ E₁)
  (sourceBase : source.forward.thenMap next₀ = first₀)
  (targetBase : target.forward.thenMap next₁ = first₁)

private def matchInto : Map (LeftMatch (leftBase := base) (leftOver := first₁))
    (LeftMatch (leftBase := base) (leftOver := next₁)) where
  apply point := ⟨(target.forward.apply point.val.1, point.val.2),
    point.property.trans (congrArg (fun map => map.apply point.val.1) targetBase).symm⟩
  natural point sub := Subtype.ext (Prod.ext (target.forward.natural point.val.1 sub) rfl)

private def matchBack : Map (LeftMatch (leftBase := base) (leftOver := next₁))
    (LeftMatch (leftBase := base) (leftOver := first₁)) where
  apply point := ⟨(target.backward.apply point.val.1, point.val.2), point.property.trans
    ((congrArg next₁.apply (target.forward_backward point.val.1)).symm.trans
      (congrArg (fun map => map.apply (target.backward.apply point.val.1)) targetBase))⟩
  natural point sub := Subtype.ext (Prod.ext (target.backward.natural point.val.1 sub) rfl)

/-- Reify a matching-map mark through exact source and target total-space
    isomorphisms that keep the named parameters. -/
def matchingUniformOfCharts (commutes : first.value.thenMap target.forward = source.forward.thenMap next.value)
    (uniform : UniformFillers (over := matchLeft next) Cofibrations.original) :
    UniformFillers (over := matchLeft first) Cofibrations.original :=
  UniformFillers.retract (larger := matchLeft next)
    { intoDomain := source.forward
      backDomain := source.backward
      intoBase := matchInto target targetBase
      backBase := matchBack target targetBase
      intoSquare point := Subtype.ext (Prod.ext
        (congrArg (fun map => map.apply point) commutes).symm
        (congrArg (fun map => map.apply point) sourceBase))
      backSquare point := Subtype.ext (Prod.ext
        ((target.backward_forward (first.value.apply (source.backward.apply point))).symm.trans
          ((congrArg target.backward.apply
            (congrArg (fun map => map.apply (source.backward.apply point)) commutes)).trans
              (congrArg (fun value => target.backward.apply (next.value.apply value))
                (source.forward_backward point))))
        ((congrArg (fun map => map.apply (source.backward.apply point)) sourceBase).symm.trans
          (congrArg next₀.apply (source.forward_backward point))))
      domainCancel := source.backward_forward
      baseCancel point := Subtype.ext (Prod.ext (target.backward_forward point.val.1) rfl) }
    uniform

end Reification

end
end NatCubical.Glue.Sections.SignatureNativeJointPathRefinementMarking
