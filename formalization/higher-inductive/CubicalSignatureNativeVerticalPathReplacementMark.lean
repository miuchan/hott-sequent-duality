import CubicalSignatureNativeSignedPathEvaluationPullback
import CubicalSignatureNativeSignedMappingPathPullback
import CubicalSignatureNativeSignedLineRefinementInverse

namespace NatCubical.Glue.Sections.SignatureNativeVerticalPathReplacementMark

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCylinders (cylinder)
open SignatureNativePrefixCodeLineModels (Endpoint Model Arrow)
open SignatureNativeCodeLineFixedFibre (read FibreArrow readMove installMove)
open SignatureNativePrefixUniverseVerticalMaps (write read write_marked write_read)
open SignatureNativeSignedPathEvaluationPullback (choose evaluation choose_apex_earlier choose_right_earlier)
open SignatureNativeSignedMappingPathFactor (middle left right)
open SignatureNativeSignedMappingPathPullback (totalPullback toPath upper_reads right_marked_of_lastUniform)
open SignatureNativeGuardedCellModelsPullbacks (TotalPullback)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers)
open PrincipalMatching (SortCategory)

universe u
noncomputable section

variable {B : Context.{u}} {P : Prefix B} {S : Shape P.paths} {ends : Bool → Endpoint S}

/-- Original relative marking over the earlier identity is witnessed
    by uniform fillers of the actual total map. -/
theorem vertical_marked {X Y : Model ends} (g : Arrow X Y) (same : X.old = Y.old)
    (overId : HEq g.native.old (P.models.id X.old))
    (filled : UniformFillers (over := g.native.value.value) Cofibrations.original) :
    SignatureNativeMixedCodeLineExtension.Marked P ends g := by
  cases X with
  | mk source sourceEnds =>
    cases source with
    | mk sourceOld sourceFamily =>
      cases Y with
      | mk target targetEnds =>
        cases target with
        | mk targetOld targetFamily =>
          change sourceOld = targetOld at same
          subst targetOld
          let vert := SignatureNativePrefixUniverseVerticalMaps.read sourceOld g.native (eq_of_heq overId)
          change (P.adjoinUniverse (cylinder S)).Marked g.native
          exact Eq.mp (congrArg (P.adjoinUniverse (cylinder S)).Marked (write_read sourceOld g.native (eq_of_heq overId)))
            ((write_marked sourceOld vert).mpr ⟨filled⟩)

section Compare

variable {X Y : Model ends} (f : Arrow X Y)

private abbrev chosen := choose f false
private abbrev upper := (evaluation ends true).component Y
private abbrev upperProjection := (chosen f).line.right.thenMap (upper (Y := Y))

private theorem comp_vertical {C : SortCategory} {a b : C.Obj}
    (same : a = b) (first : C.Hom a b) (last : C.Hom b b)
    (readFirst : HEq first (C.id b)) (readLast : last = C.id b) :
    HEq (C.thenDo first last) (C.id a) := by
  cases same
  exact heq_of_eq ((congrArg (fun m => C.thenDo m last) (eq_of_heq readFirst)).trans
    ((congrArg (C.thenDo (C.id a)) readLast).trans (C.id_then _)))

private theorem identity_heq {C : SortCategory} {a b : C.Obj} (same : a = b) :
    HEq (C.id a) (C.id b) := by cases same; rfl

private theorem upper_earlier
    (same : X.old = Y.old) (overId : HEq f.native.old (P.models.id X.old)) :
    HEq (upperProjection f).native.old (P.models.id (chosen f).line.apex.old) := by
  have first := (choose_right_earlier f false).trans
    (overId.trans (identity_heq (C := P.models) same))
  have upperOld : (upper (Y := Y)).native.old = P.models.id Y.old := rfl
  exact comp_vertical ((choose_apex_earlier f false).trans same)
    (chosen f).line.right.native.old (upper (Y := Y)).native.old first upperOld

/-- For a vertical incoming arrow, the upper projection of the
    actual chosen path pullback is uniformly filled. Its literal
    total pullback is compared to the original signed path factor
    with the same two prescribed projections. -/
private def upper_uniform
    (same : X.old = Y.old) (overId : HEq f.native.old (P.models.id X.old)) :
    UniformFillers (over := (upperProjection f).native.value.value) Cofibrations.original := by
  cases X with
  | mk X endingX =>
    cases X with
    | mk old familyX =>
      cases Y with
      | mk Y endingY =>
        cases Y with
        | mk later familyY =>
          change old = later at same
          subst later
          let X : Model ends := ⟨⟨old, familyX⟩, endingX⟩
          let Y : Model ends := ⟨⟨old, familyY⟩, endingY⟩
          let fixed : FibreArrow (read ends X) (read ends Y) := ⟨f, eq_of_heq overId⟩
          let move := readMove fixed
          let selected := chosen f
          let raw := selected.total
          have known : TotalPullback f.native.value.value
              ((evaluation ends false).component Y).native.value.value
              (left move).whole.value (toPath move).whole.value := totalPullback move
          let forward := known.lift selected.line.left.native.value.value selected.line.right.native.value.value raw.square
          let backward := raw.lift (left move).whole.value (toPath move).whole.value known.square
          have project : forward.thenMap (right move).whole.value = (upperProjection f).native.value.value := by
            have upperKnown : (toPath move).whole.value.thenMap ((upper (Y := Y)).native.value.value) =
                (right move).whole.value := congrArg (fun m => m.whole.value) (upper_reads move)
            have rightRead : forward.thenMap (toPath move).whole.value = selected.line.right.native.value.value :=
              known.lift_right _ _ _
            apply Map.equal_of_apply_eq
            intro d p
            exact ((congrArg (fun m => m.apply (forward.apply p)) upperKnown).symm).trans
              (congrArg (upper (Y := Y)).native.value.value.apply (congrArg (fun m => m.apply p) rightRead))
          have split : forward.thenMap backward = Map.identityMap selected.line.apex.native.total := by
            apply raw.hom_ext
            · exact (congrArg forward.thenMap (raw.lift_left _ _ _)).trans (known.lift_left _ _ _)
            · exact (congrArg forward.thenMap (raw.lift_right _ _ _)).trans (known.lift_right _ _ _)
          have other : backward.thenMap forward = Map.identityMap (middle move).whole.family.total := by
            apply known.hom_ext
            · exact (congrArg backward.thenMap (known.lift_left _ _ _)).trans (raw.lift_left _ _ _)
            · exact (congrArg backward.thenMap (known.lift_right _ _ _)).trans (raw.lift_right _ _ _)
          have uniform := Classical.choice (right_marked_of_lastUniform move
            (SignatureNativeSignedLineRefinementInverse.lastUniform move))
          exact UniformFillers.retract (larger := (right move).whole.value) {
            intoDomain := forward
            backDomain := backward
            intoBase := Map.identityMap _
            backBase := Map.identityMap _
            intoSquare p := congrArg (fun m => m.apply p) project
            backSquare p := (congrArg (fun m => m.apply (backward.apply p)) project).symm.trans
              (congrArg (right move).whole.value.apply (congrArg (fun m => m.apply p) other))
            domainCancel p := congrArg (fun m => m.apply p) split
            baseCancel _ := rfl } uniform

/-- The actual upper projection is an original mark whenever the
    given incoming arrow is vertical, with no mark required of that
    incoming arrow. -/
theorem upper_marked (same : X.old = Y.old) (overId : HEq f.native.old (P.models.id X.old)) :
    SignatureNativeMixedCodeLineExtension.Marked P ends (upperProjection f) :=
  vertical_marked (upperProjection f) ((choose_apex_earlier f false).trans same)
    (upper_earlier f same overId) (upper_uniform f same overId)

end Compare
end
end NatCubical.Glue.Sections.SignatureNativeVerticalPathReplacementMark
