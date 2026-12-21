import CubicalSignatureNativeCheckedTorusMovingJoint
import CubicalSignatureBrownDiagramMatching

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusMovingMatching

open BoundSides (CubeSub)
open ConstructorIdentityIntegration (NamedLine)
open PrincipalMatching (SortCategory Diagram)
open SignatureIdentityCompiler (Context)
open SignatureNativeCheckedTorusFifthStrict (CheckedBoundary)
open SignatureNativeCheckedTorusHornReplacement (Original Q atQ wedgeIn originalWedge)
open SignatureNativeCheckedTorusRecordedGuard (horns seedIn)
open SignatureNativePrefixRelativeMapSpaces (Product snd)
open SignatureNativeRawTorusProduct (Wedge)
open SignatureNativeTorusRecordedModels (Globular)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDiagramMatching (Shape matching)

universe u

noncomputable section

variable {J : SortCategory.{u+1,u+1}} (shape : Shape J) (displays : Diagram.{u+1,u+1,u+1} J) (source : shape.Node)

private abbrev display (i : shape.Node) := displays.carrier (shape.sort i)
private abbrev transport {i j : shape.Node} (edge : shape.Edge i j) := displays.arrow (shape.arrow edge)

/-- Read the actual value in the matching diagram on the specified branch. -/
def branch {i : shape.Node} (edge : shape.Edge source i) : Map (matching shape displays source) (display shape displays i) where
  apply point := point.val edge
  natural _ _ := rfl

/-- The prescribed downstream lines satisfy each actual refinement
    triangle as an equality of whole cubical lines. -/
structure Downstream (N : Context.{u}) where
  line : ∀ {i}, shape.Edge source i → NamedLine N (display shape displays i)
  commutes : ∀ {i j} (edge : shape.Edge source i) (further : shape.Edge i j),
    (line edge).map (transport shape displays further) = line (shape.compose edge further)

variable {N : Context.{u}} (downstream : Downstream shape displays source N)

private def ending (side : Bool) : Map N (matching shape displays source) where
  apply p := ⟨fun edge => ((downstream.line edge).endpoint side).apply p, fun edge further =>
    congrArg (fun line => (line.endpoint side).apply p) (downstream.commutes edge further)⟩
  natural p sub := Subtype.ext (funext fun _ => funext fun edge => ((downstream.line edge).endpoint side).natural p sub)

/-- Form the single prescribed joint line in the literal matching
    limit, with every downstream restriction retained. -/
def assemble : NamedLine N (matching shape displays source) where
  value p := ⟨fun edge => (downstream.line edge).value p, fun edge further =>
    congrArg (fun line => line.value p) (downstream.commutes edge further)⟩
  natural p sub := Subtype.ext (funext fun _ => funext fun edge => (downstream.line edge).natural p sub)
  endpoint := ending shape displays source downstream
  end_at p side := Subtype.ext (funext fun _ => funext fun edge => (downstream.line edge).end_at p side)

theorem assemble_reads {i : shape.Node} (edge : shape.Edge source i) :
    (assemble shape displays source downstream).map (branch shape displays source edge) = downstream.line edge := rfl

variable (S : CheckedBoundary.{u}) (before : Original S) (joint : Map S.E (matching shape displays source))
  (prescribed : Downstream shape displays source (Product Globular.{u} (Q S)))

/-- The lifting data may be checked separately against each of the
    prescribed branches of the actual finite matching diagram. -/
structure Compatibility where
  starts : ∀ {i} (edge : shape.Edge source i), (prescribed.line edge).endpoint false =
    before.map.value.thenMap (joint.thenMap (branch shape displays source edge))
  ends : ∀ {i} (edge : shape.Edge source i), (atQ S seedIn).thenMap ((prescribed.line edge).endpoint true) =
    (horns S).thenMap (joint.thenMap (branch shape displays source edge))
  wedge : ∀ {d i} (point : (Product Wedge.{u} (Q S)).At d) (edge : shape.Edge source i),
    (prescribed.line edge).value ((atQ S wedgeIn).apply point) =
      (display shape displays i).restrict
        ((joint.thenMap (branch shape displays source edge)).apply ((originalWedge S before).apply point)) CubeSub.weaken

variable (fits : Compatibility shape displays source S before joint prescribed)

/-- Package all component equations as the exact source and target
    caps and stationary wedge of the actual matching projection. -/
def target : SignatureNativeCheckedTorusMovingJoint.Target S before joint where
  line := assemble shape displays source prescribed
  starts := Map.equal_of_apply_eq fun p => Subtype.ext (funext fun _ => funext fun edge =>
    congrArg (fun name => name.apply p) (fits.starts edge))
  ends := Map.equal_of_apply_eq fun p => Subtype.ext (funext fun _ => funext fun edge =>
    congrArg (fun name => name.apply p) (fits.ends edge))
  wedge p := Subtype.ext (funext fun _ => funext fun edge => fits.wedge p edge)

variable (kan : Kan Cofibrations.original joint)

abbrev lifted := SignatureNativeCheckedTorusMovingJoint.namedTrack S before joint
  (target shape displays source S before joint prescribed fits) kan

/-- The single actual checker motion reads exactly as every prescribed
    downstream motion, including the two endpoints. -/
theorem lifted_reads {i : shape.Node} (edge : shape.Edge source i) :
    (lifted shape displays source S before joint prescribed fits kan).map (joint.thenMap (branch shape displays source edge)) =
      prescribed.line edge :=
  (congrArg (fun line => line.map (branch shape displays source edge))
    (SignatureNativeCheckedTorusMovingJoint.namedTrack_projects S before joint
      (target shape displays source S before joint prescribed fits) kan)).trans
    (assemble_reads shape displays source prescribed edge)

variable (parameter : Map (matching shape displays source) (Q S)) (projects : joint.thenMap parameter = S.projection)
  (upperParameter : ((assemble shape displays source prescribed).endpoint true).thenMap parameter = snd Globular.{u} (Q S))

abbrev selected := SignatureNativeCheckedTorusMovingJoint.selected S before joint
  (target shape displays source S before joint prescribed fits) kan parameter projects upperParameter

/-- The actual checked upper member reads exactly the prescribed upper
    member of every downstream branch. -/
theorem selected_reads {i : shape.Node} (edge : shape.Edge source i) :
    ((selected shape displays source S before joint prescribed fits kan parameter projects upperParameter).map.value.thenMap
      (joint.thenMap (branch shape displays source edge))) = (prescribed.line edge).endpoint true :=
  (congrArg (fun name => name.thenMap (branch shape displays source edge))
    (SignatureNativeCheckedTorusMovingJoint.selected_reads S before joint
      (target shape displays source S before joint prescribed fits) kan parameter projects upperParameter)).trans
    (congrArg (fun line => line.endpoint true) (assemble_reads shape displays source prescribed edge))

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusMovingMatching
