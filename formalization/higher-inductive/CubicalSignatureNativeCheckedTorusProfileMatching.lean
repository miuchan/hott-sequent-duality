import CubicalSignatureNativeCheckedTorusRelativeRankSelection

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusProfileMatching

open BoundSides (CubeSub)
open ConstructorIdentityIntegration (NamedLine)
open PrincipalMatching (SortCategory Diagram DiagramMap)
open SignatureIdentityCompiler (Context)
open SignatureMixedFramePullbacks (constantLine)
open SignatureNativeCheckedTorusFifthStrict renaming Diagram → CheckedDiagram
open SignatureNativeCheckedTorusHornReplacement (Original Q atQ wedgeIn originalWedge hornEnd)
open SignatureNativeCheckedTorusRecordedGuard (horns seedIn)
open SignatureNativePrefixRelativeMapSpaces (Product snd)
open SignatureNativeRawTorusProduct (Wedge)
open SignatureNativeTorusRecordedModels (Globular)
open SignatureNativeCheckedTorusMovingMatching (Downstream Compatibility assemble assemble_reads)
open SignatureNativeCheckedTorusRelativeRankSelection (displays)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDiagramMatching (Shape matching matchingCone matchingMap relativeMatching)

universe u

noncomputable section

private theorem line_ext {A E : Context.{u}} {first next : NamedLine A E}
    (values : @first.value = @next.value) (ends : first.endpoint = next.endpoint) : first = next := by
  cases first
  cases next
  cases values
  cases ends
  rfl

/-- A constant name remains constant when mapped out of its profile. -/
theorem constant_map {A E B : Context.{u}} (name : Map A E) (along : Map E B) :
    (constantLine name).map along = constantLine (name.thenMap along) :=
  line_ext (funext fun _ => funext fun p => (along.natural (name.apply p) CubeSub.weaken).symm) rfl

variable {J : SortCategory.{u+1,u+1}} (D : CheckedDiagram.{u,u+1,u+1} J) (shape : Shape J)
  (P : Diagram.{u+1,u+1,u+1} J) (projection : DiagramMap (displays D) P) (source : shape.Node)

private abbrev checked := D.object (shape.sort source)
private abbrev names := Product Globular.{u} (Q (checked D shape source))

/-- The exterior profile together with the exact full matching tuple. -/
abbrev Joint := (matchingMap shape projection source).pullback (matchingCone shape P source)

abbrev joint : Map (checked D shape source).E (Joint D shape P projection source) := relativeMatching shape projection source

abbrev targetProfile := (matchingMap shape projection source).pullbackProjection (matchingCone shape P source)

private abbrev targetMatching := (matchingMap shape projection source).pullbackForget (matchingCone shape P source)

abbrev targetBranch {i : shape.Node} (edge : shape.Edge source i) :=
  (targetMatching D shape P projection source).thenMap (SignatureNativeCheckedTorusMovingMatching.branch shape (displays D) source edge)

variable (before : Original (checked D shape source))
  (downstream : Downstream shape (displays D) source (names D shape source))

private abbrev originalProfile := before.map.value.thenMap (projection.component (shape.sort source))
private abbrev exterior := constantLine (originalProfile D shape P projection source before)
private abbrev grouped := assemble shape (displays D) source downstream

variable (fixed : ∀ {i} (edge : shape.Edge source i),
    (downstream.line edge).map (projection.component (shape.sort i)) =
      (exterior D shape P projection source before).map (P.arrow (shape.arrow edge)))

include fixed in
private theorem line_over {d : Nat} (point : (names D shape source).At d) :
    (matchingMap shape projection source).apply ((grouped D shape source downstream).value point) =
      (matchingCone shape P source).apply ((exterior D shape P projection source before).value point) :=
  Subtype.ext (funext fun _ => funext fun edge => congrArg (fun line => line.value point) (fixed edge))

include fixed in
private theorem end_over (side : Bool) {d : Nat} (point : (names D shape source).At d) :
    (matchingMap shape projection source).apply (((grouped D shape source downstream).endpoint side).apply point) =
      (matchingCone shape P source).apply (((exterior D shape P projection source before).endpoint side).apply point) :=
  Subtype.ext (funext fun _ => funext fun edge => congrArg (fun line => (line.endpoint side).apply point) (fixed edge))

/-- The descendant motions and the original constant profile together
    form a line in the literal Reedy matching target. -/
def line : NamedLine (names D shape source) (Joint D shape P projection source) where
  value p := ⟨((exterior D shape P projection source before).value p, (grouped D shape source downstream).value p),
    line_over D shape P projection source before downstream (@fixed) p⟩
  natural p sub := Subtype.ext (Prod.ext ((exterior D shape P projection source before).natural p sub)
    ((grouped D shape source downstream).natural p sub))
  endpoint side := ⟨fun p => ⟨(((exterior D shape P projection source before).endpoint side).apply p,
      ((grouped D shape source downstream).endpoint side).apply p), end_over D shape P projection source before downstream (@fixed) side p⟩,
    fun p sub => Subtype.ext (Prod.ext (((exterior D shape P projection source before).endpoint side).natural p sub)
      (((grouped D shape source downstream).endpoint side).natural p sub))⟩
  end_at p side := Subtype.ext (Prod.ext ((exterior D shape P projection source before).end_at p side)
    ((grouped D shape source downstream).end_at p side))

theorem line_profile : (line D shape P projection source before downstream (@fixed)).map
    (targetProfile D shape P projection source) = exterior D shape P projection source before := rfl

theorem line_branch {i : shape.Node} (edge : shape.Edge source i) :
    (line D shape P projection source before downstream (@fixed)).map
      (targetBranch D shape P projection source edge) = downstream.line edge :=
  assemble_reads shape (displays D) source downstream edge

variable (fits : Compatibility shape (displays D) source (checked D shape source) before
    (matchingCone shape (displays D) source) downstream)
  (seed : (atQ (checked D shape source) seedIn).thenMap (originalProfile D shape P projection source before) =
    (horns (checked D shape source)).thenMap (projection.component (shape.sort source)))

/-- The actual matching request holds the original profile, both upper
    checker horns, and the stationary wedge simultaneously. -/
def target : SignatureNativeCheckedTorusMovingJoint.Target (checked D shape source) before (joint D shape P projection source) where
  line := line D shape P projection source before downstream (@fixed)
  starts := Map.equal_of_apply_eq fun p => Subtype.ext (Prod.ext rfl
    (Subtype.ext (funext fun _ => funext fun edge => congrArg (fun name => name.apply p) (fits.starts edge))))
  ends := Map.equal_of_apply_eq fun p => Subtype.ext (Prod.ext (congrArg (fun name => name.apply p) seed)
    (Subtype.ext (funext fun _ => funext fun edge => congrArg (fun name => name.apply p) (fits.ends edge))))
  wedge p := Subtype.ext (Prod.ext rfl
    (Subtype.ext (funext fun _ => funext fun edge => fits.wedge p edge)))

variable (kan : Kan Cofibrations.original (joint D shape P projection source))

private abbrev room := target D shape P projection source before downstream (@fixed) fits seed

abbrev lifted := SignatureNativeCheckedTorusMovingJoint.namedTrack (checked D shape source) before
  (joint D shape P projection source) (room D shape P projection source before downstream (@fixed) fits seed) kan

private abbrev projects := SignatureNativeCheckedTorusMovingJoint.namedTrack_projects (checked D shape source) before
  (joint D shape P projection source) (room D shape P projection source before downstream (@fixed) fits seed) kan

abbrev lifted_start := SignatureNativeCheckedTorusMovingJoint.namedTrack_start (checked D shape source) before
  (joint D shape P projection source) (room D shape P projection source before downstream (@fixed) fits seed) kan

abbrev lifted_seed := SignatureNativeCheckedTorusMovingJoint.namedTrack_seed (checked D shape source) before
  (joint D shape P projection source) (room D shape P projection source before downstream (@fixed) fits seed) kan

abbrev lifted_wedge {d : Nat} (point : (Product Wedge.{u} (Q (checked D shape source))).At d) := SignatureNativeCheckedTorusMovingJoint.namedTrack_wedge (checked D shape source) before
  (joint D shape P projection source) (room D shape P projection source before downstream (@fixed) fits seed) kan point

/-- The entire selected checker motion holds its original profile. -/
theorem lifted_profile : (lifted D shape P projection source before downstream (@fixed) fits seed kan).map
    (projection.component (shape.sort source)) = exterior D shape P projection source before :=
  (congrArg (fun value => value.map (targetProfile D shape P projection source))
    (projects D shape P projection source before downstream (@fixed) fits seed kan)).trans
    (line_profile D shape P projection source before downstream (@fixed))

/-- The same motion reads each originally prescribed downstream line. -/
theorem lifted_branch {i : shape.Node} (edge : shape.Edge source i) :
    (lifted D shape P projection source before downstream (@fixed) fits seed kan).map (D.family (shape.arrow edge)).value =
      downstream.line edge :=
  (congrArg (fun value => value.map (targetBranch D shape P projection source edge))
    (projects D shape P projection source before downstream (@fixed) fits seed kan)).trans
    (line_branch D shape P projection source before downstream (@fixed) edge)

/-- If the profile reads the original source arity, the lifted checker
    motion has the required constant source parameter along its whole line. -/
theorem lifted_arity (arity : Map (P.carrier (shape.sort source)) (Q (checked D shape source)))
    (over : (projection.component (shape.sort source)).thenMap arity = (checked D shape source).projection) :
    (lifted D shape P projection source before downstream (@fixed) fits seed kan).map (checked D shape source).projection =
      constantLine (snd Globular.{u} (Q (checked D shape source))) :=
  (congrArg ((lifted D shape P projection source before downstream (@fixed) fits seed kan).map) over.symm).trans
    ((congrArg (fun line => line.map arity) (lifted_profile D shape P projection source before downstream (@fixed) fits seed kan)).trans
      ((constant_map (originalProfile D shape P projection source before) arity).trans
        (congrArg constantLine (Map.equal_of_apply_eq fun point =>
          (congrArg (fun map => map.apply (before.map.value.apply point)) over).trans (before.map.over point)))))

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusProfileMatching
