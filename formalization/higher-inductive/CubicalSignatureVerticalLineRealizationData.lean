import CubicalSignatureBrownDenominatorComparison
import CubicalSignatureAlgebraMapCubes
import CubicalDependentPaths

namespace NatCubical.Glue.Sections.SignatureVerticalLineRealizationData

open BoundSides (CubeSub)
open NatCubical.DependentVectors (pathArgument pathArgument_natural pathArgument_endpoint endpointArgument)
open SignatureAlgebraMapCubes (Parameters)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownDenominators
  (ContractedFibres)

universe u

noncomputable section

variable {A : Presheaf.{u}}

/-- Insert an actual signed endpoint into the representable parameter. -/
def face (side : Bool) : Map A (Parameters A 1) where
  apply value := (value, Quot.mk _ (fun _ => endpointArgument side))
  natural _ _ := by cases side <;> rfl

variable (line : ∀ {d}, A.At d → A.At (d+1))
  (natural : ∀ {d e} (value : A.At d) (sub : CubeSub d e),
    A.restrict (line value) sub.lift = line (A.restrict value sub))

private theorem congruentAt {d : Nat} (value : A.At d) {one next : CubeSub 1 d}
    (same : CubeEquivalent one next) :
    A.restrict (line value) (pathArgument (one 0)) = A.restrict (line value) (pathArgument (next 0)) :=
  A.congruent _ (fun axis evaluation => Fin.cases (same 0 evaluation) (fun _ => rfl) axis)

/-- A natural vertical line defines a homotopy on the product with the
    representable interval, including connections and reversals. -/
def interval : Map (Parameters A 1) A where
  apply point := Quot.lift (fun ticks => A.restrict (line point.1) (pathArgument (ticks 0)))
    (fun _ _ agrees => congruentAt line point.1 agrees) point.2
  natural point sub := by
    obtain ⟨value, clock⟩ := point
    induction clock using Quot.ind with
    | mk ticks =>
      change A.restrict (A.restrict (line value) (pathArgument (ticks 0))) sub =
        A.restrict (line (A.restrict value sub)) (pathArgument ((ticks 0).subst sub))
      exact (A.compose _ _ _).trans
        ((congrArg (A.restrict (line value)) (pathArgument_natural (ticks 0) sub).symm).trans
          ((A.compose _ _ _).symm.trans (congrArg (fun path => A.restrict path _) (natural value sub))))

theorem interval_face (side : Bool) {d : Nat} (value : A.At d) :
    ((face (A := A) side).thenMap (interval line natural)).apply value = A.restrict (line value) (CubeSub.close side) :=
  congrArg (A.restrict (line value)) (pathArgument_endpoint side)

variable {B : Presheaf.{u}} {projection : Map A B} (fibres : ContractedFibres projection)

abbrev fibreInterval := interval fibres.line fibres.natural

theorem fibreInterval_lower : (face (A := A) false).thenMap (fibreInterval fibres) =
    projection.thenMap fibres.centre :=
  Map.equal_of_apply_eq fun value => (interval_face fibres.line fibres.natural false value).trans (fibres.lower value)

theorem fibreInterval_upper : (face (A := A) true).thenMap (fibreInterval fibres) = Map.identityMap A :=
  Map.equal_of_apply_eq fun value => (interval_face fibres.line fibres.natural true value).trans (fibres.upper value)

theorem fibreInterval_section : fibres.centre.thenMap projection = Map.identityMap B :=
  Map.equal_of_apply_eq fibres.sectionAt

end
end NatCubical.Glue.Sections.SignatureVerticalLineRealizationData
