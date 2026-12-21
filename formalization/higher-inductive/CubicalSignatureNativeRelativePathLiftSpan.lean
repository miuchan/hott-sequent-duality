import CubicalSignatureNativeUpperPathUniform
import CubicalSignatureBrownMappingPathFibration

namespace NatCubical.Glue.Sections.SignatureNativeRelativePathLiftSpan

open BoundSides (CubeSub)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers)
open BrownMappingPaths (paths endpoint applyPaths relativeLower relativeLowerUniform)
open BrownMappingPathFibration (relativeEndsMap relativeEndsKan)
open SignatureNativeUpperPathUniform (relativeUpper)
open CubicalMaps (Iso)

universe u
noncomputable section

variable {A B S : Presheaf.{u}} (p : Map A B) (line : Map S (paths B))

/-- One exact prescribed lift together with the entire moving line. -/
def relativeEnd (side : Bool) : Map (paths A) ((endpoint B side).pullback p) where
  apply point := ⟨((endpoint A side).apply point, p.apply point),
    p.natural point (CubeSub.close side)⟩
  natural point sub := Subtype.ext (Prod.ext ((endpoint A side).natural point sub) (p.natural point sub.lift))

def relativeEndUniform (kan : Kan Cofibrations.original p) (side : Bool) :
    UniformFillers (over := relativeEnd p side) Cofibrations.original := by
  cases side
  · exact relativeLowerUniform p kan
  · exact SignatureNativeUpperPathUniform.uniform p kan

/-- The whole actual lifts of the prescribed moving line. -/
abbrev whole := (applyPaths p).pullback line

/-- The same parameters with a specified lifted value at this side. -/
abbrev endSpace (side : Bool) := p.pullback (line.thenMap (endpoint B side))

/-- Read the exact chosen side of the whole line, without recomputing
    the prescribed base motion. -/
def atEnd (side : Bool) : Map (whole p line) (endSpace p line side) where
  apply x := ⟨(x.val.1, (endpoint A side).apply x.val.2),
    (p.natural x.val.2 (CubeSub.close side)).symm.trans
      (congrArg (endpoint B side).apply x.property)⟩
  natural x sub := Subtype.ext (Prod.ext rfl ((endpoint A side).natural x.val.2 sub))

private def request (side : Bool) : Map (endSpace p line side) ((endpoint B side).pullback p) where
  apply x := ⟨(x.val.2, line.apply x.val.1), x.property.symm⟩
  natural x sub := Subtype.ext (Prod.ext rfl (line.natural x.val.1 sub))

private abbrev carried (side : Bool) := (relativeEnd p side).pullback (request p line side)

private def chart (side : Bool) : Iso (whole p line) (carried p line side) where
  forward := ⟨fun x => ⟨((atEnd p line side).apply x, x.val.2),
    Subtype.ext (Prod.ext rfl x.property)⟩,
    fun x sub => Subtype.ext (Prod.ext ((atEnd p line side).natural x sub) rfl)⟩
  backward := ⟨fun x => ⟨(x.val.1.val.1, x.val.2), congrArg (fun a => a.val.2) x.property⟩,
    fun _ _ => rfl⟩
  backward_forward _ := rfl
  forward_backward x := Subtype.ext (Prod.ext
    (Subtype.ext (Prod.ext rfl (congrArg (fun a => a.val.1) x.property))) rfl)

/-- Both evaluation maps are originally uniform, for arbitrary
    prescribed base lines and any original-face relative Kan map. -/
def uniform (kan : Kan Cofibrations.original p) (side : Bool) :
    UniformFillers (over := atEnd p line side) Cofibrations.original :=
  let e := chart p line side
  UniformFillers.retract (larger := (relativeEnd p side).pullbackProjection (request p line side))
    { intoDomain := e.forward
      backDomain := e.backward
      intoBase := Map.identityMap _
      backBase := Map.identityMap _
      intoSquare _ := rfl
      backSquare x := congrArg (fun row => row.val.1) (e.forward_backward x)
      domainCancel := e.backward_forward
      baseCancel _ := rfl } ((relativeEndUniform p kan side).pullback (request p line side))

/-- Specialization to a true moving pair of complete boundary paths.
    A lift is a whole square whose other two boundaries are chosen by
    the square itself. -/
abbrev squareLifts {A B S : Presheaf.{u}} (project : Map A B)
    (sides : Map S (paths (BrownMappingPathFibration.relativeEnds project))) :=
  whole (relativeEndsMap project) sides

/-- Supplying either remaining wall of such a square admits originally
    uniform lifts through the exact square request and original base. -/
def squareUniform {A B S : Presheaf.{u}} (project : Map A B)
    (sides : Map S (paths (BrownMappingPathFibration.relativeEnds project)))
    (kan : Kan Cofibrations.original project) (side : Bool) :
    UniformFillers (over := atEnd (relativeEndsMap project) sides side) Cofibrations.original :=
  uniform (relativeEndsMap project) sides (relativeEndsKan project kan) side

end
end NatCubical.Glue.Sections.SignatureNativeRelativePathLiftSpan
