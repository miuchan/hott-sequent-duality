import CubicalSignatureNativeStationaryJointPathAction

namespace NatCubical.Glue.Sections.SignatureNativeStationaryJointPath

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels

universe u

section Evaluation

variable {E J Q : Context.{u}} (over : Map E J) (outside : Map J Q)
  (relativeKan : Kan Cofibrations.original over) (exteriorKan : Kan Cofibrations.original outside)

/-- Both evaluations preserve the same composed choice of fillers. -/
theorem exterior_preserves (side : Bool) :
    (exterior over outside side).Preserves (kan over outside relativeKan exteriorKan)
      (DependentSum.composedKan exteriorKan relativeKan) := by
  cases side
  · exact SignatureNativeJointRefinementConnector.leftTotal_preserves (FamilyMap.identityFamily outside)
      (FamilyMap.identityFamily over) relativeKan relativeKan exteriorKan
  · exact SignatureNativeJointRefinementConnector.rightTotal_preserves (FamilyMap.identityFamily outside)
      (FamilyMap.identityFamily over) relativeKan relativeKan exteriorKan exteriorKan
      (FamilyMap.identity_preserves exteriorKan)

end Evaluation

section Action

variable {E F G A B C : Context.{u}} {over₀ : Map E A} {over₁ : Map F B} {over₂ : Map G C}
  {base₀ : Map A B} {base₁ : Map B C}
  (first : FamilyMap over₀ over₁ base₀) (next : FamilyMap over₁ over₂ base₁)

theorem action_value_congr {otherBase : Map A B} {other : FamilyMap over₀ over₁ otherBase}
    (same : first.value = other.value) :
    action first = action other :=
  Map.equal_of_apply_eq fun point => Subtype.ext (Prod.ext
    (congrArg (fun f => f.apply point.val.1) same) (congrArg (fun f => f.apply point.val.2) same))

theorem action_identity (over : Map E A) :
    action (FamilyMap.identityFamily over) = Map.identityMap _ :=
  Map.equal_of_apply_eq fun _ => Subtype.ext rfl

theorem action_compose : action (first.thenFamily next) = (action first).thenMap (action next) :=
  Map.equal_of_apply_eq fun _ => Subtype.ext rfl

variable {N M : Context.{u}} (names : Map N M) (start₀ : Map N E) (start₁ : Map M F)
  (line₀ : RelativeMapHomotopy (start₀.thenMap over₀) over₀)
  (line₁ : RelativeMapHomotopy (start₁.thenMap over₁) over₁)
  (starts₀ : (line₀.atEnd false).value = start₀) (starts₁ : (line₁.atEnd false).value = start₁)

variable (wholeLine : ∀ {d} (point : N.At d),
  first.value.apply (line₀.line point) = line₁.line (names.apply point))

include wholeLine in
/-- A strict equation on the complete trajectories already gives the
    strict equation on each named endpoint. -/
theorem named_endpoint_natural (side : Bool) :
    (line₀.atEnd side).value.thenMap first.value = names.thenMap (line₁.atEnd side).value :=
  Map.equal_of_apply_eq fun point => (first.value.natural (line₀.line point) (CubeSub.close side)).symm.trans
    (congrArg (fun p => F.restrict p (CubeSub.close side)) (wholeLine point))

include wholeLine in
/-- Naturality of the full stationary name follows from the complete
    line equation, with the lower named point determined by its first endpoint. -/
theorem name_natural :
    (name over₀ start₀ line₀ starts₀).thenMap (action first) = names.thenMap (name over₁ start₁ line₁ starts₁) := by
  have lower := starts₀ ▸ (named_endpoint_natural first names start₀ start₁ line₀ line₁ wholeLine false)
  have starts : start₀.thenMap first.value = names.thenMap start₁ := lower.trans (congrArg names.thenMap starts₁)
  exact Map.equal_of_apply_eq fun point => Subtype.ext (Prod.ext
    (congrArg (fun f => f.apply point) starts) (wholeLine point))

end Action

end NatCubical.Glue.Sections.SignatureNativeStationaryJointPath
