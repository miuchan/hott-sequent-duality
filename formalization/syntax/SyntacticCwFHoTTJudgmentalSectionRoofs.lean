import SyntacticCwFHoTTJudgmentalBrownFactorization
import CubicalSignatureIdentityTelescopeSectionRoofs

namespace SyntacticCwF.HoTTComprehension.Judgmental

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.OperationalHypercovers
  (Pullback HypercoverSystem Cocycle)
open NatCubical.Glue.Sections.SignatureIdentityTelescopeSectionRoofs (Tower TupleRoof chart)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Inverse)

variable {X Y : TelescopeContext}

/-- Stably weak displays provide denominators for actual strict roofs in
    the judgmental category. The stability condition is part of the marker. -/
def RoofDenominator (arrow : Arrow X Y) : Prop := Nonempty (PresentedDisplay arrow) ∧ WeakUnderPullback arrow

noncomputable def sectionHypercoverSystem : HypercoverSystem (D := category) RoofDenominator where
  identities X := by
    let inverse : Inverse (E := category) (category.id X) :=
      ⟨category.id X, category.id_then (category.id X), category.id_then (category.id X)⟩
    refine ⟨⟨isoDisplay (category.id X) inverse⟩, ?_⟩
    intro Z along square
    exact actualContextualPathObjects.weak_of_iso (inverseOfPullbackRight (swapPullback square) inverse)
  composition := by
    intro X Y Z first next firstDenominator nextDenominator
    obtain ⟨⟨firstDisplay⟩, firstStable⟩ := firstDenominator
    obtain ⟨⟨nextDisplay⟩, nextStable⟩ := nextDenominator
    exact ⟨⟨firstDisplay.compose nextDisplay⟩, firstStable.compose firstDisplay nextDisplay nextStable⟩
  isomorphisms := by
    intro X Y arrow iso
    obtain ⟨inverse⟩ := iso
    refine ⟨⟨isoDisplay arrow inverse⟩, ?_⟩
    intro Z along square
    exact actualContextualPathObjects.weak_of_iso (inverseOfPullbackRight (swapPullback square) inverse)
  baseChange := fun front back certified =>
    let pullback := (Classical.choice certified.1).pullback front
    ⟨pullback.square, ⟨⟨pullback.display⟩, WeakUnderPullback.reindex certified.2 pullback.square⟩⟩

/-- The original source projection of any contextual path is an admitted
    denominator, with its actual display presentation. -/
theorem contextualSource_denominator (Y : TelescopeContext) : RoofDenominator (contextualPath Y).source :=
  ⟨⟨sourceDisplay Y⟩, contextualSource_weakUnderPullback Y⟩

/-- The category of strict two-legged roofs using the admitted written
    denominators and their actual commuting refinements. -/
def strictRoofCategory (X Y : TelescopeContext) : SortCategory := Cocycle.category (D := category) RoofDenominator X Y

/-- The actual displayed path endpoint projection pulled back at the
    prescribed pair of arrows. This is the fixed-endpoint section problem. -/
noncomputable def pathFibre (left right : Arrow X Y) :
    DisplayedPullback ((actualEndpointLimit Y).lift left right) (joint Y) :=
  (jointDisplay Y).pullback ((actualEndpointLimit Y).lift left right)

noncomputable def pathRoofTower (left right : Arrow X Y) :
    Tower category X 1 (comp (pathFibre left right).square.left (category.id X)) :=
  .add .root (pathFibre left right).square

/-- A tuple on a roof has an actual path coordinate. Its endpoints are the
    prescribed arrows composed with that same denominator. -/
theorem pathRoof_endpoints (left right : Arrow X Y) (roof : TupleRoof RoofDenominator (pathRoofTower left right)) :
    comp roof.data.2.val (contextualPath Y).source = comp roof.left left ∧
      comp roof.data.2.val (contextualPath Y).target = comp roof.left right := by
  let endpoints := actualEndpointLimit Y
  let path := roof.data.2.val
  have names : comp roof.left (endpoints.lift left right) = comp path (joint Y) := roof.data.2.property
  constructor
  · calc
      _ = comp (comp path (joint Y)) endpoints.square.first :=
        ((category.assoc _ _ _).trans (congrArg (comp path) (joint_first Y endpoints))).symm
      _ = comp (comp roof.left (endpoints.lift left right)) endpoints.square.first :=
        congrArg (fun arrow => comp arrow endpoints.square.first) names.symm
      _ = _ := (category.assoc _ _ _).trans (congrArg (comp roof.left) (endpoints.lift_left left right))
  · calc
      _ = comp (comp path (joint Y)) endpoints.square.second :=
        ((category.assoc _ _ _).trans (congrArg (comp path) (joint_second Y endpoints))).symm
      _ = comp (comp roof.left (endpoints.lift left right)) endpoints.square.second :=
        congrArg (fun arrow => comp arrow endpoints.square.second) names.symm
      _ = _ := (category.assoc _ _ _).trans (congrArg (comp roof.left) (endpoints.lift_right left right))

/-- Read the abstract section-roof comparison at the original concrete
    endpoint problem, in every nerve degree. -/
theorem pathRoof_roundtrip {left right : Arrow X Y} {degree : Nat}
    (simplex : NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves.Nerve.Simplex
      (NatCubical.Glue.Sections.SignatureIdentityTelescopeSectionRoofs.tuples RoofDenominator (pathRoofTower left right)) degree) :
    let name := NatCubical.Glue.Sections.SignatureIdentityTelescopeSectionRoofs.name RoofDenominator (pathRoofTower left right)
    let read := NatCubical.Glue.Sections.SignatureIdentityTelescopeSectionRoofs.read RoofDenominator (pathRoofTower left right)
    NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves.Nerve.map read
      (NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves.Nerve.map name simplex) = simplex :=
  NatCubical.Glue.Sections.SignatureIdentityTelescopeSectionRoofs.read_name_simplex RoofDenominator (pathRoofTower left right) simplex

end SyntacticCwF.HoTTComprehension.Judgmental
