import CubicalSignatureNativeJointMappingPathFactorization

namespace NatCubical.Glue.Sections.SignatureNativeJointPathRightMark

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeJointMappingPathFactorization
  (Apex forget RightMatch matchLeft lowerRequest refinedRight forgetUniform)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownMappingPaths (relativeLower endpoint)
open BrownDenominators (UniformFillers)

universe u

noncomputable section

variable {E Q R B : Context.{u}} {over : Map E Q} {rightOver : Map R B}
  {rightBase : Map Q B} (right : FamilyMap over rightOver rightBase)

private abbrev Match := RightMatch (rightBase := rightBase) (rightOver := rightOver)
private abbrev index := rightBase.pullbackForget rightOver

private def pointFamily : FamilyMap (index (rightBase := rightBase) (rightOver := rightOver)) rightOver rightBase :=
  ⟨rightBase.pullbackProjection rightOver, fun p => p.property.symm⟩

private abbrev upperIndex := matchLeft (refinedRight right)
private abbrev Reversed := Apex (pointFamily (rightBase := rightBase) (rightOver := rightOver))
private abbrev lowerIndex := matchLeft (refinedRight (pointFamily (rightBase := rightBase) (rightOver := rightOver)))
private abbrev ReversedPullback := (matchLeft right).pullback (lowerIndex (rightBase := rightBase) (rightOver := rightOver))

private def rev {d : Nat} (p : R.At (d+1)) : R.At (d+1) := R.restrict p (reverseLineSub d)

private theorem rev_over {d : Nat} (p : R.At (d+1)) (q : B.At d)
    (same : rightOver.apply p = B.restrict q CubeSub.weaken) :
    rightOver.apply (rev p) = B.restrict q CubeSub.weaken := by
  unfold rev
  rw [← rightOver.natural, same, B.compose, reverseLine_weaken]

private def turn : Map (Apex right) (Reversed (rightBase := rightBase) (rightOver := rightOver)) where
  apply p := ⟨((upperIndex right).apply p, rev p.val.2),
    Subtype.ext (Prod.ext (restrict_reverseLine_close R p.val.2 false)
      (rev_over p.val.2 (rightBase.apply (over.apply p.val.1))
        (congrArg (fun v => v.val.2) p.property)))⟩
  natural p sub := Subtype.ext (Prod.ext ((upperIndex right).natural p sub)
    (restrict_reverseLine_lift R p.val.2 sub))

private def intoReversed : Map (Apex right) (ReversedPullback right) where
  apply p := ⟨((turn right).apply p, p.val.1), Subtype.ext (Prod.ext
    ((congrArg (fun v => v.val.1) p.property).symm.trans
      (restrict_reverseLine_close R p.val.2 true).symm) rfl)⟩
  natural p sub := Subtype.ext (Prod.ext ((turn right).natural p sub) rfl)

private def fromReversed : Map (ReversedPullback right) (Apex right) where
  apply p := ⟨(p.val.2, rev p.val.1.val.2), Subtype.ext (Prod.ext
    ((restrict_reverseLine_close R p.val.1.val.2 false).trans
      (congrArg (fun v => v.val.1) p.property).symm)
    (rev_over p.val.1.val.2 (rightBase.apply (over.apply p.val.2))
      ((congrArg (fun v => v.val.2) p.val.1.property).trans
        (congrArg (fun q => B.restrict (rightBase.apply q) CubeSub.weaken)
          (congrArg (fun v => v.val.2) p.property).symm))))⟩
  natural p sub := Subtype.ext (Prod.ext rfl (restrict_reverseLine_lift R p.val.1.val.2 sub))

private abbrev finishReversed : Map (ReversedPullback right) (Match (rightBase := rightBase) (rightOver := rightOver)) :=
  ((matchLeft right).pullbackProjection (lowerIndex (rightBase := rightBase) (rightOver := rightOver))).thenMap (forget pointFamily)

/-- If the original right matching leg is uniformly marked, the right
    matching leg after the vertical mapping-path replacement is marked.
    Reverse the vertical path, then fill its new lower end and the
    original matching problem by two uniform pullback projections. -/
def rightUniform
    (original : UniformFillers (over := matchLeft right) Cofibrations.original)
    (kan : Kan Cofibrations.original rightOver) :
    UniformFillers (over := matchLeft (refinedRight right)) Cofibrations.original :=
  UniformFillers.retract (larger := finishReversed right)
    { intoDomain := intoReversed right
      backDomain := fromReversed right
      intoBase := Map.identityMap _
      backBase := Map.identityMap _
      intoSquare _ := rfl
      backSquare p := Subtype.ext (Prod.ext
        ((restrict_reverseLine_close R p.val.1.val.2 true).trans (congrArg (fun v => v.val.1) p.val.1.property))
        (congrArg (fun v => v.val.2) p.property))
      domainCancel p := Subtype.ext (Prod.ext rfl (restrict_reverseLine_twice R p.val.2))
      baseCancel _ := rfl }
    ((original.pullback (lowerIndex (rightBase := rightBase) (rightOver := rightOver))).compose
      (forgetUniform pointFamily kan))

end
end NatCubical.Glue.Sections.SignatureNativeJointPathRightMark
