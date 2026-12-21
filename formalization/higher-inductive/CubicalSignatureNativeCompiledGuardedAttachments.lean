import CubicalSignatureNativePrefixGuardedCellAttachment
import CubicalSignatureNativePrefixAttachmentHomotopyPullback
import CubicalSignatureNativeLocalBoundaryPresentation

namespace NatCubical.Glue.Sections.SignatureNativeCompiledGuardedAttachments

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixGuardedEndpoints (Rule Model)
open SignatureNativePrefixGuardedCellAttachment (includeGuard guardValue seedOver index fits attached oldLeg newLeg
  request sourceRead)
open SignatureNativePrefixCellAttachment (Cocone descend ext glue)
open SignatureNativePrefixCellAttachmentCubes (cubeBoundaries relativeIso)
open SignatureNativePrefixRelativeMapSpaces (Space)
open SignatureNativePrefixCheckedEndpointBoundaries (Target)
open SignatureNativePrefixResolutionDescent (Guard enter)
open SignatureNativeCompiledBoundaryComparison (Presentation)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Functor)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CubicalMaps (Iso)

universe u x y v

noncomputable section

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  {D : Shape P} {entry : Endpoint D} {motion : Motions entry}
  (rule : Rule entry motion)

abbrev result (X : C.Obj) := SignatureNativePrefixGuardedCellAttachment.base rule X

section Transport

variable {X Y Z : C.Obj} (f : C.Hom X Y)

private theorem guardSquare :
    (guardValue rule X).thenMap ((entry.change f).value.thenMap (oldLeg rule Y)) =
      (includeGuard rule X).thenMap ((rule.input.change f).thenMap (newLeg rule Y)) :=
  (congrArg (fun map => map.thenMap (oldLeg rule Y)) (rule.boundary.natural f)).trans
    ((congrArg (rule.guard.change f).thenMap (glue (includeGuard rule Y) (guardValue rule Y))).trans
      (congrArg (fun map => map.thenMap (newLeg rule Y)) (rule.includeGuard.natural f)).symm)

/-- An earlier model arrow transports the actual literal attachment
    over the declared result, using both original attaching maps. -/
def transport : FamilyMap (result rule X) (result rule Y) (D.change f) where
  value := descend (includeGuard rule X) (guardValue rule X)
    ((entry.change f).value.thenMap (oldLeg rule Y)) ((rule.input.change f).thenMap (newLeg rule Y))
    (guardSquare rule f)
  over := by
    have square :
        (descend (includeGuard rule X) (guardValue rule X) ((entry.change f).value.thenMap (oldLeg rule Y))
          ((rule.input.change f).thenMap (newLeg rule Y)) (guardSquare rule f)).thenMap (result rule Y) =
          (result rule X).thenMap (D.change f) :=
      ext (includeGuard rule X) (guardValue rule X) (Map.equal_of_apply_eq (entry.change f).over) (rule.result.natural f).symm
    intro _ point
    exact congrArg (fun map => map.apply point) square

theorem transport_seed :
    (oldLeg rule X).thenMap (transport rule f).value = (entry.change f).value.thenMap (oldLeg rule Y) := rfl

theorem transport_cell :
    (newLeg rule X).thenMap (transport rule f).value = (rule.input.change f).thenMap (newLeg rule Y) := rfl

theorem transport_id (X : C.Obj) : (transport rule (C.id X)).value = Map.identityMap (attached rule X) :=
  ext (includeGuard rule X) (guardValue rule X) (congrArg (fun map => map.thenMap (oldLeg rule X)) (entry.map_id X))
    (congrArg (fun map => map.thenMap (newLeg rule X)) (rule.input.change_id X))

theorem transport_comp (g : C.Hom Y Z) :
    (transport rule f).value.thenMap (transport rule g).value = (transport rule (C.thenDo f g)).value :=
  ext (includeGuard rule X) (guardValue rule X)
    (congrArg (fun map => map.thenMap (oldLeg rule Z)) (entry.map_comp f g).symm)
    (congrArg (fun map => map.thenMap (newLeg rule Z)) (rule.input.change_comp f g).symm)

/-- The already chosen native constructor value reads the transported
    attachment by its original request. -/
theorem request_transport {model : Model rule} (f : C.Hom X model.old) :
    (transport rule f).value.thenMap (sourceRead rule model).value = (request rule X model f).value :=
  ext (includeGuard rule X) (guardValue rule X) (first := (transport rule f).value.thenMap (sourceRead rule model).value)
    (next := (request rule X model f).value) rfl rfl

theorem request_unique {model : Model rule} (f : C.Hom X model.old)
    (candidate : FamilyMap (result rule X) (entry.family model.old).family.projection (D.change f))
    (seedRead : (oldLeg rule X).thenMap candidate.value = (entry.change f).value)
    (cellRead : (newLeg rule X).thenMap candidate.value = (rule.input.change f).thenMap model.value) :
    candidate = request rule X model f := by
  have same : candidate.value = (request rule X model f).value :=
    ext (includeGuard rule X) (guardValue rule X) seedRead cellRead
  exact FamilyMap.equal_of_value_eq fun point => congrArg (fun map => map.apply point) same

end Transport

section Universal

variable (X : C.Obj) {E : Context.{u}} (overE : Map E (D.space X))

/-- The original seed map and actual guarded constructor value,
    both in the literal slice of the declared result. -/
abbrev TargetData := Cocone (includeGuard rule X) (guardValue rule X) (seedOver (entry := entry) X) (index rule X) overE

def extend (data : TargetData rule X overE) : FamilyMap (result rule X) overE (Map.identityMap _) :=
  Cocone.name (includeGuard rule X) (guardValue rule X) (fits rule X) data

theorem extend_seed (data : TargetData rule X overE) :
    (oldLeg rule X).thenMap (extend rule X overE data).value = data.onSeed := rfl

theorem extend_cell (data : TargetData rule X overE) :
    (newLeg rule X).thenMap (extend rule X overE data).value = data.onCell := rfl

theorem extend_unique (data : TargetData rule X overE) (map : FamilyMap (result rule X) overE (Map.identityMap _))
    (seedRead : (oldLeg rule X).thenMap map.value = data.onSeed)
    (cellRead : (newLeg rule X).thenMap map.value = data.onCell) :
    map = extend rule X overE data := by
  have same : map.value = (extend rule X overE data).value :=
    ext (includeGuard rule X) (guardValue rule X) seedRead cellRead
  exact FamilyMap.equal_of_value_eq fun point => congrArg (fun move => move.apply point) same

/-- The universal property of the actual raw attachment holds on
    whole relative map cubes in every degree. -/
def mappingIso : Iso (Space (result rule X) overE)
    (cubeBoundaries (includeGuard rule X) (guardValue rule X) (seedOver (entry := entry) X) (index rule X) overE) :=
  relativeIso (includeGuard rule X) (guardValue rule X) (seedOver (entry := entry) X) (index rule X) (fits rule X) overE

section Test

open SignatureNativePrefixTestArities (Tests)
open SignatureNativePrefixTestEndpointCorner (TestLifting)
open SignatureNativePrefixAttachmentTestMaps (CartesianUnion)
open SignatureNativePrefixCompatibleTestArity (RightProper)
open SignatureNativePrefixDerivedArityReplacement (Model)
open SignatureNativePrefixSliceTestHomotopies (Laws)
open SignatureNativePrefixAttachmentHomotopyPullback (toHomotopyPullback toHomotopyPullback_weak)

/-- Computing the raw relative mapping space as a homotopy pullback
    only uses target test fibrancy, the original monic guard, and
    the stated model laws. -/
theorem mapping_homotopy_pullback {test : Tests.{u}} (lifting : TestLifting test) (cartesian : CartesianUnion test)
    (laws : Laws test) (proper : RightProper test) (model : Model test) (fibrant : test.relative overE) :
    test.weak (toHomotopyPullback (includeGuard rule X) (guardValue rule X) (seedOver (entry := entry) X) (index rule X)
      (fits rule X) overE) :=
  toHomotopyPullback_weak (includeGuard rule X) (guardValue rule X) (seedOver (entry := entry) X) (index rule X)
    (fits rule X) overE lifting cartesian laws proper model
    (SignatureNativePrefixGuardedCellAttachment.guard_mono rule X) fibrant

end Test

end Universal

section Compiled

variable {B₀ : Context.{u}} {prior : Prefix B₀} {shape : Shape prior.paths}
  {output : Endpoint shape} {paths : Motions output}
  {host : Host.{u}} {scope : Scope.{u}} {site : Site prior.paths scope} {declared : RawTerm}
  {target : Target output host site declared} {full : Guard scope.base} {I : Type v}
  (presentation : Presentation (motion := paths) target full I) (X : prior.models.Obj) (i : I)

/-- The new cell of the literal compiled attachment reads the
    independently checked native piece on each of its original faces. -/
theorem compiled_face_cell :
    ((((enter site.parameter presentation.cover i).map X).thenMap (includeGuard presentation.rule X)).thenMap
      (newLeg presentation.rule X)) =
      (((presentation.clauses i).read.native.map X).thenMap (oldLeg presentation.rule X)) :=
  (congrArg ((enter site.parameter presentation.cover i).map X).thenMap
    (glue (includeGuard presentation.rule X) (guardValue presentation.rule X)).symm).trans
      (congrArg (fun map => (map.map X).thenMap (oldLeg presentation.rule X))
        (SignatureNativePrefixCheckedBoundaryCech.reads presentation.clauses full presentation.cover
          presentation.recheck presentation.corners i))

end Compiled
end
end NatCubical.Glue.Sections.SignatureNativeCompiledGuardedAttachments
