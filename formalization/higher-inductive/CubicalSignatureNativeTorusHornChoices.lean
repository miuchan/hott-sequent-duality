import CubicalSignatureNativeCylinderLeftLifting
import CubicalSignatureNativeTorusHornAttachment

namespace NatCubical.Glue.Sections.SignatureNativeTorusHornChoices

open SignatureIdentityCompiler (Context)
open SignatureNativePathInputRule (Clock clockGuard)
open SignatureNativeGuardedCellFilling (faceContext inclusion)
open SignatureNativePrefixRelativeMapSpaces (Product tensor)
open SignatureNativePrefixSignedClockSystems (single_holds)
open SignatureNativeRawTorusProduct (ClockSquare signed)
open SignatureNativeTorusHornAttachment (horn hornInclusion capName)
open SignatureNativeTorusSweepMaps (insertEnd)
open SignatureAlgebraMapCubes (Parameters forget)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers)

universe u

noncomputable section

private abbrev atParameter {A B Q : Context.{u}} (arrow : Map A B) := tensor arrow (Map.identityMap Q)

private def sideShape : Map (Product (faceContext clockGuard) Clock.{u}) (faceContext horn.{u}) where
  apply p := ⟨(p.1.val, p.2), .inl p.1.property⟩
  natural _ _ := rfl

variable {Q U V : Context.{u}} (over : Map U V)
  (goal : Map (Product ClockSquare.{u} Q) V) (data : Map (Product (faceContext horn.{u}) Q) U)
  (fits : data.thenMap over = (atParameter hornInclusion).thenMap goal)

private abbrev sides := (atParameter sideShape).thenMap data
private abbrev cap := (atParameter capName).thenMap data

include fits in
private theorem sides_over :
    (sides data).thenMap over = (atParameter (SignatureNativeCylinderLeftLifting.walls clockGuard)).thenMap goal :=
  congrArg (atParameter sideShape).thenMap fits

include fits in
private theorem cap_over :
    (cap data).thenMap over = (atParameter (insertEnd Clock.{u} false)).thenMap goal :=
  congrArg (atParameter capName).thenMap fits

private theorem cap_fits :
    (atParameter (inclusion clockGuard)).thenMap (cap data) =
    (atParameter (insertEnd (faceContext clockGuard) false)).thenMap (sides data) := rfl

/-- Keep the entire original horn fixed at every exterior rank. This
    choice space includes the bottom method and both vertical walls. -/
abbrev Choices :=
  SignatureNativeCylinderLeftLifting.Choices clockGuard over goal (sides data) (sides_over over goal data fits)
    false (cap data) (cap_over over goal data fits) (cap_fits data)

abbrev projection :=
  SignatureNativeCylinderLeftLifting.choiceProjection clockGuard over goal (sides data) (sides_over over goal data fits)
    false (cap data) (cap_over over goal data fits) (cap_fits data)

def uniform (kan : Kan Cofibrations.original over) :
    UniformFillers (over := projection over goal data fits) Cofibrations.original :=
  SignatureNativeCylinderLeftLifting.choicesUniform clockGuard over goal (sides data) (sides_over over goal data fits)
    false (cap data) (cap_over over goal data fits) (cap_fits data) kan

abbrev contracted (kan : Kan Cofibrations.original over) := (uniform over goal data fits kan).contractedFibres

def constant (track : Map (Product ClockSquare.{u} Q) U) (reads : track.thenMap over = goal)
    (retains : (atParameter hornInclusion).thenMap track = data) (d : Nat) :
    (Choices over goal data fits).At d :=
  SignatureNativeCylinderLeftLifting.constantExtension clockGuard over goal (sides data)
    (sides_over over goal data fits) false (cap data) (cap_over over goal data fits) (cap_fits data)
    ⟨track, reads, congrArg (atParameter sideShape).thenMap retains,
      congrArg (atParameter capName).thenMap retains⟩ d

private abbrev expand {A B : Context.{u}} (d : Nat) (name : Map (Product A Q) B) : Map (Product A (Parameters Q d)) B :=
  (tensor (Map.identityMap A) (forget Q d)).thenMap name

variable {d : Nat} (cube : (Choices over goal data fits).At d)

private abbrev extension :=
  SignatureNativeCylinderLeftLifting.readCube clockGuard over goal (sides data) (sides_over over goal data fits)
    false (cap data) (cap_over over goal data fits) (cap_fits data) cube

/-- Read the actual filled square at the given exterior rank. -/
abbrev fill : Map (Product ClockSquare.{u} (Parameters Q d)) U := (extension over goal data fits cube).track

theorem fill_over : (fill over goal data fits cube).thenMap over = expand d goal :=
  (extension over goal data fits cube).base

/-- The read square restricts to the literal horn on all generalized
    probes, including the overlap between the walls and the cap. -/
theorem fill_horn :
    (atParameter hornInclusion).thenMap (fill over goal data fits cube) = expand d data := by
  apply Map.equal_of_apply_eq
  rintro e ⟨⟨⟨j, k⟩, visible⟩, parameter⟩
  rcases visible with wall | below
  · let probe : (Product (Product (faceContext clockGuard) Clock.{u}) (Parameters Q d)).At e :=
      ((⟨j, wall⟩, k), parameter)
    exact congrArg (fun map => map.apply probe) (extension over goal data fits cube).wall
  · have fixed : k = signed false := congrArg ULift.up ((single_holds false k).mp below)
    subst k
    let probe : (Product Clock.{u} (Parameters Q d)).At e := (j, parameter)
    exact congrArg (fun map => map.apply probe) (extension over goal data fits cube).cap

open BoundSides (CubeSub) in
theorem fill_restrict {e : Nat} (sub : CubeSub d e) :
    (tensor (Map.identityMap ClockSquare.{u}) (SignatureAlgebraMapCubes.time Q sub)).thenMap
      (fill over goal data fits cube) =
    fill over goal data fits ((Choices over goal data fits).restrict cube sub) :=
  SignatureNativeCylinderLeftLifting.readCube_restrict clockGuard over goal (sides data)
    (sides_over over goal data fits) false (cap data) (cap_over over goal data fits) (cap_fits data) cube sub

end
end NatCubical.Glue.Sections.SignatureNativeTorusHornChoices
