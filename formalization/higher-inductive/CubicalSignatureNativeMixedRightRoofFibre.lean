import CubicalSignatureOneSidedRoofFibre
import CubicalSignatureNativeMarkedTransportRowLifts
import CubicalSignatureNativeTransportPreservesMarkedLifts

namespace NatCubical.Glue.Sections.SignatureNativeMixedRightRoofFibre

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint Model)
open SignatureNativeVaryingReedySpans (transport)
open SignatureNativeMarkedTransportRowLifts (earlierLine earlierSpan lineLift)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Inverse)
open GuardedCarrierReflection
open SignatureSimplicialFibrantReduction (nativeRealization)
open BrownDenominators (UniformFillers)
open SignatureNativeCodeLineTableMatching (matching)
open SignatureMarkedRowCartesianLifts (Lift)
open SignatureOneSidedRoofFibre (Roof Move category)
open SignatureNativeMarkedLineTableReindexing (object projection)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {S : Shape P.paths} {ends : Bool → Endpoint S}

section Lift

variable {A : P.models.Obj} (X : Model ends)
  (left : P.models.Hom A X.old)
  (fills : ∀ side, UniformFillers (over := matching ((ends side).change left)) Cofibrations.original)

private abbrev line := object X left fills

/-- Transport of the actual relative table projection is Cartesian in
    the original span category for arbitrary leading earlier arrows. -/
def transportedLift : Lift (earlierSpan ends) ((transport ends).obj X) rfl left where
  source := (transport ends).obj (line X left fills)
  read := rfl
  project := (transport ends).map (projection X left fills)
  projects := rfl
  factor read leading g fit := by
    cases read
    exact SignatureNativeTransportPreservesMarkedLifts.factor X left fills g leading fit
  factor_base read leading g fit := by
    cases read
    rfl
  factor_project read leading g fit := by
    cases read
    exact SignatureNativeTransportPreservesMarkedLifts.factor_commutes X left fills g leading fit
  factor_unique read leading g fit candidate over agrees := by
    cases read
    exact SignatureNativeTransportPreservesMarkedLifts.factor_unique X left fills g leading fit candidate over agrees

end Lift

section Map

variable {A D : P.models.Obj} {X Y : Model ends}
  (readX : X.old = D) (left : P.models.Hom A D) (right : P.models.Hom A Y.old)

/-- Transport keeps the two original legs of the roof and each
    refinement over the earlier identity. -/
def onRoofs :
    RoofLocalization.Functor (category (earlierLine ends) (X := X) (Y := Y) readX left right)
      (category (earlierSpan ends) (X := (transport ends).obj X) (Y := (transport ends).obj Y)
        readX left right) where
  obj r := ⟨⟨(transport ends).obj r.apex.val, r.apex.property⟩,
    (transport ends).map r.incoming, (transport ends).map r.outgoing, r.incoming_reads, r.outgoing_reads⟩
  map f := ⟨⟨(transport ends).map f.value.val, f.value.property⟩,
    ((transport ends).map_comp _ _).symm.trans (congrArg (transport ends).map f.left_reads),
    ((transport ends).map_comp _ _).symm.trans (congrArg (transport ends).map f.right_reads)⟩
  map_id r := Move.ext _ _ _ _ (Subtype.ext ((transport ends).map_id r.apex.val))
  map_comp f g := Move.ext _ _ _ _ (Subtype.ext ((transport ends).map_comp f.value.val g.value.val))

end Map

variable {A : P.models.Obj} (X Y : Model ends)
  (left : P.models.Hom A X.old) (right : P.models.Hom A Y.old)
  (fills : ∀ side, UniformFillers (over := matching ((ends side).change left)) Cofibrations.original)

abbrev lineFactor :=
  SignatureOneSidedRoofFibre.factor (earlierLine ends) (Y := Y) rfl left right (lineLift ends X left fills)

abbrev spanFactor :=
  SignatureOneSidedRoofFibre.factor (earlierSpan ends)
    (X := (transport ends).obj X) (Y := (transport ends).obj Y) (show X.old = X.old from rfl) left right (transportedLift X left fills)

abbrev original := onRoofs (X := X) (Y := Y) rfl left right
abbrev factored := onRoofs (X := line X left fills) (Y := Y) rfl (P.models.id A) right

private theorem comparisonAt (r : Roof (earlierLine ends) (X := X) (Y := Y) rfl left right) :
    (spanFactor X Y left right fills).obj ((original X Y left right).obj r) =
      (factored X Y left right fills).obj ((lineFactor X Y left right fills).obj r) := by
  let lineLeg := ((lineFactor X Y left right fills).obj r).incoming
  let comparison := ((original X Y left right).obj r)
  have gets := (transportedLift X left fills).factor_unique comparison.apex.property (P.models.id A)
    comparison.incoming (comparison.incoming_reads.trans (P.models.id_then left).symm)
    ((transport ends).map lineLeg) ((lineFactor X Y left right fills).obj r).incoming_reads
    (((transport ends).map_comp lineLeg (projection X left fills)).symm.trans
      (congrArg (transport ends).map
        (SignatureOneSidedRoofFibre.factor_projects (earlierLine ends) rfl left right (lineLift ends X left fills) r)))
  exact Roof.ext (earlierSpan ends) (X := (transport ends).obj (line X left fills))
    (Y := (transport ends).obj Y) rfl (P.models.id A) right rfl (heq_of_eq gets.symm) HEq.rfl

/-- The one-sided chart commutes strictly with native transport on
    the whole roof category, without a lift on the right. -/
theorem commutes :
    (original X Y left right).comp (spanFactor X Y left right fills) =
      (lineFactor X Y left right fills).comp (factored X Y left right fills) :=
  Functor.ext_pointwise (comparisonAt X Y left right fills) (fun {_ _} _ =>
    Move.heq (earlierSpan ends) (X := (transport ends).obj (line X left fills))
      (Y := (transport ends).obj Y) rfl (P.models.id A) right
      (comparisonAt X Y left right fills _) (comparisonAt X Y left right fills _) HEq.rfl)

private def realizedFactor {C B : PrincipalMatching.SortCategory.{u+1,u+1}} (p : Functor C B)
    {A D : B.Obj} {X Y : C.Obj} (readX : p.obj X = D)
    (left : B.Hom A D) (right : B.Hom A (p.obj Y)) (lift : Lift p X readX left) :
    Inverse (nativeRealization.nerveFunctor.map (SignatureOneSidedRoofFibre.factor p readX left right lift)) := by
  let e := nativeRealization.nerveFunctor
  let forward := SignatureOneSidedRoofFibre.factor p readX left right lift
  let back := SignatureOneSidedRoofFibre.forget p readX left right lift
  exact ⟨e.map back, (e.map_comp forward back).symm.trans
    ((congrArg e.map (SignatureOneSidedRoofFibre.factor_forget p readX left right lift)).trans (e.map_id _)),
    (e.map_comp back forward).symm.trans
      ((congrArg e.map (SignatureOneSidedRoofFibre.forget_factor p readX left right lift)).trans (e.map_id _))⟩

private def lineFactorInverse :=
  realizedFactor (earlierLine ends) (X := X) (Y := Y) rfl left right (lineLift ends X left fills)

private def spanFactorInverse :=
  realizedFactor (earlierSpan ends) (X := (transport ends).obj X) (Y := (transport ends).obj Y)
    (show X.old = X.old from rfl) left right (transportedLift X left fills)

/-- The realized comparison of original roofs over the specified two
    earlier legs follows from comparison of the mixed-right fibres.
    This only reindexes the incoming leg. -/
def realizedOfMixed
    (inverted : Inverse (nativeRealization.nerveFunctor.map (factored X Y left right fills))) :
    Inverse (nativeRealization.nerveFunctor.map (original X Y left right)) := by
  let e := nativeRealization.nerveFunctor
  have square := (e.map_comp (original X Y left right) (spanFactor X Y left right fills)).symm.trans
    ((congrArg e.map (commutes X Y left right fills)).trans
      (e.map_comp (lineFactor X Y left right fills) (factored X Y left right fills)))
  exact InvertibleSquare.top square
    (lineFactorInverse X Y left right fills)
    (spanFactorInverse X Y left right fills)
    inverted

/-- Comparison of original roofs also detects the realized comparison
    of the fixed-left, arbitrary-right model. -/
def realizedMixedOfOriginal
    (inverted : Inverse (nativeRealization.nerveFunctor.map (original X Y left right))) :
    Inverse (nativeRealization.nerveFunctor.map (factored X Y left right fills)) := by
  let e := nativeRealization.nerveFunctor
  have square := (e.map_comp (original X Y left right) (spanFactor X Y left right fills)).symm.trans
    ((congrArg e.map (commutes X Y left right fills)).trans
      (e.map_comp (lineFactor X Y left right fills) (factored X Y left right fills)))
  exact InvertibleSquare.bottom square
    (lineFactorInverse X Y left right fills)
    (spanFactorInverse X Y left right fills)
    inverted

end
end NatCubical.Glue.Sections.SignatureNativeMixedRightRoofFibre
