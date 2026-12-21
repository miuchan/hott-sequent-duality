import CubicalSignatureNativeTorusHornChoices
import CubicalSignatureBrownMultiMatching

namespace NatCubical.Glue.Sections.SignatureNativeFilledWedgeChoices

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeGuardedCellFilling (faceContext)
open SignatureNativeGuardedCellCorners (onePoint)
open SignatureNativeRawTorusProduct (Wedge ClockSquare)
open SignatureNativeTorusHornAttachment (FilledWedge Names boundary filler filler_guard horn hornInclusion namedWedge)
open SignatureNativePrefixRelativeMapSpaces (Product tensor)
open SignatureAlgebraMapCubes (Parameters forget time)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers)
open BrownMultiMatching (product productMap uniformProduct)

universe u

noncomputable section

variable {Q U V : Context.{u}} (over : Map U V)
  (goal : Map (Product FilledWedge.{u} Q) V) (held : Map (Product Wedge.{u} Q) U)
  (fits : held.thenMap over = (tensor namedWedge (Map.identityMap Q)).thenMap goal)

private abbrev goalAt (side : Bool) := (tensor (filler side) (Map.identityMap Q)).thenMap goal
private abbrev heldAt (side : Bool) := (tensor (boundary side) (Map.identityMap Q)).thenMap held

include fits in
private theorem fitsAt (side : Bool) :
    (heldAt held side).thenMap over = (tensor hornInclusion (Map.identityMap Q)).thenMap (goalAt goal side) :=
  (congrArg (tensor (boundary side) (Map.identityMap Q)).thenMap fits).trans
    (congrArg (fun move => (tensor move (Map.identityMap Q)).thenMap goal) (filler_guard side).symm)

private abbrev Orders := ULift.{u+1} Bool

/-- Both entire composition horns with the same original wedge held fixed. -/
abbrev Choices := product fun side : Orders =>
  SignatureNativeTorusHornChoices.Choices over (goalAt goal side.down) (heldAt held side.down)
    (fitsAt over goal held fits side.down)

abbrev projection := productMap fun side : Orders =>
  SignatureNativeTorusHornChoices.projection over (goalAt goal side.down) (heldAt held side.down)
    (fitsAt over goal held fits side.down)

def uniform (kan : Kan Cofibrations.original over) :
    UniformFillers (over := projection over goal held fits) Cofibrations.original :=
  uniformProduct (fun side : Orders => SignatureNativeTorusHornChoices.uniform over (goalAt goal side.down)
    (heldAt held side.down) (fitsAt over goal held fits side.down) kan)

abbrev contracted (kan : Kan Cofibrations.original over) := (uniform over goal held fits kan).contractedFibres

private abbrev expand {A B : Context.{u}} (d : Nat) (name : Map (Product A Q) B) : Map (Product A (Parameters Q d)) B :=
  (tensor (Map.identityMap A) (forget Q d)).thenMap name

variable {d : Nat} (cube : (Choices over goal held fits).At d)

private abbrev cell (side : Bool) :=
  SignatureNativeTorusHornChoices.fill over (goalAt goal side) (heldAt held side)
    (fitsAt over goal held fits side) (cube ⟨side⟩)

private def names : Names (Parameters Q d) U where
  onWedge := expand d held
  onFiller := cell over goal held fits cube
  agrees side := (SignatureNativeTorusHornChoices.fill_horn over (goalAt goal side) (heldAt held side)
    (fitsAt over goal held fits side) (cube ⟨side⟩)).symm

/-- Assemble both full fillers into the original filled wedge, at
    every exterior rank. -/
abbrev fill := (names over goal held fits cube).name

theorem fill_wedge :
    (tensor namedWedge (Map.identityMap (Parameters Q d))).thenMap (fill over goal held fits cube) =
      expand d held :=
  congrArg Names.onWedge (Names.read_name (names over goal held fits cube))

theorem fill_order (side : Bool) :
    (tensor (filler side) (Map.identityMap (Parameters Q d))).thenMap (fill over goal held fits cube) =
      cell over goal held fits cube side :=
  congrArg (fun names => names.onFiller side) (Names.read_name (names over goal held fits cube))

theorem fill_over : (fill over goal held fits cube).thenMap over = expand d goal := by
  apply Names.map_ext
  · exact (congrArg (fun name => name.thenMap over) (fill_wedge over goal held fits cube)).trans
      (congrArg (forget Q d |> tensor (Map.identityMap Wedge.{u})).thenMap fits)
  · intro side
    exact (congrArg (fun name => name.thenMap over) (fill_order over goal held fits cube side)).trans
      (SignatureNativeTorusHornChoices.fill_over over (goalAt goal side) (heldAt held side)
        (fitsAt over goal held fits side) (cube ⟨side⟩))

theorem fill_restrict {e : Nat} (sub : CubeSub d e) :
    (tensor (Map.identityMap FilledWedge.{u}) (time Q sub)).thenMap (fill over goal held fits cube) =
      fill over goal held fits ((Choices over goal held fits).restrict cube sub) := by
  apply Names.map_ext
  · exact (congrArg (fun name => (tensor (Map.identityMap Wedge.{u}) (time Q sub)).thenMap name)
      (fill_wedge over goal held fits cube)).trans
      (fill_wedge over goal held fits ((Choices over goal held fits).restrict cube sub)).symm
  · intro side
    exact (congrArg (fun name => (tensor (Map.identityMap ClockSquare.{u}) (time Q sub)).thenMap name)
      (fill_order over goal held fits cube side)).trans
      ((SignatureNativeTorusHornChoices.fill_restrict over (goalAt goal side) (heldAt held side)
        (fitsAt over goal held fits side) (cube ⟨side⟩) sub).trans
        (fill_order over goal held fits ((Choices over goal held fits).restrict cube sub) side).symm)

end
end NatCubical.Glue.Sections.SignatureNativeFilledWedgeChoices
