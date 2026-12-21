import CubicalSignatureNativeResolvedCodeIdentityInstallation

namespace NatCubical.Glue.Sections.SignatureNativeResolvedCodeIdentityChoicePaths

open BoundSides (CubeSub)
open ConstructorIdentityIntegration (NamedLine)
open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixCodeLineModels (Model)
open SignatureNativeCodeLinePullbacks (Cylinder endpointMap nameLine nameLine_endpoint)
open SignatureNativeCodeLineGeometry (cylinderMap cylinder_comp)
open SignatureNativeLocalizedDecodedPoint (Checked)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownDenominators
  (UniformFillers)

universe u
noncomputable section

section Carrier

variable {A R : Context.{u}} (projection : Map R A)
  (uniform : UniformFillers (over := projection) Cofibrations.original)
  (selected : Map A R) (reads : selected.thenMap projection = Map.identityMap A)

private def namedPath : NamedLine A R where
  value q := uniform.contractedFibres.line (selected.apply q)
  natural q sub := (uniform.contractedFibres.natural (selected.apply q) sub).trans
    (congrArg uniform.contractedFibres.line (selected.natural q sub))
  endpoint side := if side then selected else uniform.contractedFibres.centre
  end_at q side := by
    cases side
    · exact (uniform.contractedFibres.lower (selected.apply q)).trans
        (congrArg uniform.contractedFibres.centre.apply (congrArg (fun m => m.apply q) reads))
    · exact uniform.contractedFibres.upper (selected.apply q)

/-- A per-model selected section is joined to the common chosen fibre
    centre by an actual natural cubical line over the original input. -/
def sectionPath : Map (Cylinder A) R := nameLine (namedPath projection uniform selected reads)

theorem sectionPath_end (side : Bool) :
    (endpointMap A side).thenMap (sectionPath projection uniform selected reads) =
      if side then selected else uniform.contractedFibres.centre :=
  nameLine_endpoint (namedPath projection uniform selected reads) side

def parameter (A : Context.{u}) : Map (Cylinder A) A :=
  ⟨Prod.fst, fun _ _ => rfl⟩

/-- Comparison changes only the chosen lift and the comparison clock;
    the old original argument is the literal projection throughout. -/
theorem sectionPath_over :
    (sectionPath projection uniform selected reads).thenMap projection =
      parameter A := by
  apply Map.equal_of_apply_eq
  rintro d ⟨q, clock⟩
  induction clock using Quot.ind with
  | mk cube =>
    let step := substituteNewest (cube 0)
    change projection.apply (R.restrict (uniform.contractedFibres.line (selected.apply q)) step) = q
    have stay := (uniform.contractedFibres.overLine (selected.apply q)).trans
      (congrArg (fun x => A.restrict x CubeSub.weaken) (congrArg (fun m => m.apply q) reads))
    exact (projection.natural _ step).symm.trans ((congrArg (fun x => A.restrict x step) stay).trans
      ((A.compose q CubeSub.weaken step).trans
        ((congrArg (A.restrict q) (funext fun _ => rfl)).trans (A.identity q))))

end Carrier

section ResolvedLine

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}
  {first last : RawTerm} (lower : Checked host site first) (upper : Checked host site last)

open SignatureNativeResolvedCodeIdentityInstallation (ends joint)

variable (X : Model (ends lower upper))

private abbrev argumentSpace := site.input.space X.old
private abbrev resolutionSpace := (joint lower upper).arity.space X.old
private abbrev projection := (joint lower upper).toArgument.map X.old

variable (chosen : Map (argumentSpace lower upper X) (resolutionSpace lower upper X))
  (reads : chosen.thenMap (projection lower upper X) = Map.identityMap _)

private abbrev jointPath := sectionPath (projection lower upper X) ((joint lower upper).uniform X.old) chosen reads

/-- Reindex the whole installed line through a second clock comparing
    sections. Its original line clock is retained as the other coordinate. -/
def comparisonFamily : Fibrant.{u+1,u} (Cylinder (Cylinder (argumentSpace lower upper X))) :=
  X.family.reindex (cylinderMap (jointPath lower upper X chosen reads))

theorem comparisonFamily_end (side : Bool) :
    (comparisonFamily lower upper X chosen reads).reindex (cylinderMap (endpointMap (argumentSpace lower upper X) side)) =
      X.family.reindex (cylinderMap (if side then chosen else
        (((joint lower upper).uniform X.old).contractedFibres).centre)) :=
  (Fibrant.reindex_compose X.family (cylinderMap (jointPath lower upper X chosen reads))
    (cylinderMap (endpointMap (argumentSpace lower upper X) side))).trans
      (congrArg (fun map => X.family.reindex map)
        ((cylinder_comp (endpointMap (argumentSpace lower upper X) side) (jointPath lower upper X chosen reads)).symm.trans
          (congrArg cylinderMap (sectionPath_end (projection lower upper X) ((joint lower upper).uniform X.old) chosen reads side))))

/-- The two exact original-line comparisons have the same central
    family for any choices of objectwise section. -/
theorem commonCentre (other : Map (argumentSpace lower upper X) (resolutionSpace lower upper X))
    (otherReads : other.thenMap (projection lower upper X) = Map.identityMap _) :
    (comparisonFamily lower upper X chosen reads).reindex (cylinderMap (endpointMap (argumentSpace lower upper X) false)) =
      (comparisonFamily lower upper X other otherReads).reindex (cylinderMap (endpointMap (argumentSpace lower upper X) false)) :=
  (comparisonFamily_end lower upper X chosen reads false).trans
    (comparisonFamily_end lower upper X other otherReads false).symm

end ResolvedLine
end
end NatCubical.Glue.Sections.SignatureNativeResolvedCodeIdentityChoicePaths
