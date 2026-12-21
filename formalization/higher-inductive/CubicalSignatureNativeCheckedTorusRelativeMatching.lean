import CubicalSignatureNativeCheckedTorusMovingMatching

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusRelativeMatching

open BoundSides (CubeSub)
open ConstructorIdentityIntegration (NamedLine)
open PrincipalMatching (SortCategory Diagram)
open SignatureIdentityCompiler (Context)
open SignatureMixedFramePullbacks (constantLine)
open SignatureNativeCheckedTorusFifthStrict (CheckedBoundary)
open SignatureNativeCheckedTorusHornReplacement (Original Q atQ wedgeIn originalWedge hornEnd)
open SignatureNativeCheckedTorusRecordedGuard (horns seedIn)
open SignatureNativeTorusCheckedHornNames (selected_over)
open SignatureNativePrefixRelativeMapSpaces (Product snd)
open SignatureNativeRawTorusProduct (Wedge)
open SignatureNativeTorusRecordedModels (Globular)
open SignatureNativeCheckedTorusMovingMatching (Downstream Compatibility assemble assemble_reads)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDiagramMatching (Shape matching)
open BrownMultiMatching (product)

universe u

noncomputable section

variable {J : SortCategory.{u+1,u+1}} (shape : Shape J) (displays : Diagram.{u+1,u+1,u+1} J) (source : shape.Node)
  (S : CheckedBoundary.{u}) (space : shape.Node → Context.{u})
  (projection : ∀ i, Map (displays.carrier (shape.sort i)) (space i))
  (change : ∀ {i}, shape.Edge source i → Map (Q S) (space i))

private abbrev Slot := Σ i, shape.Edge source i
private abbrev indices := product (fun slot : Slot shape source => space slot.1)
private abbrev coordinate {i : shape.Node} (edge : shape.Edge source i) :=
  SignatureNativeCheckedTorusMovingMatching.branch shape displays source edge

private def targetIndices : Map (matching shape displays source) (indices shape source space) where
  apply values slot := (projection slot.1).apply ((coordinate shape displays source slot.2).apply values)
  natural values sub := funext fun slot => (projection slot.1).natural ((coordinate shape displays source slot.2).apply values) sub

private def sourceIndices : Map (Q S) (indices shape source space) where
  apply point slot := (change slot.2).apply point
  natural point sub := funext fun slot => (change slot.2).natural point sub

/-- A coherent matching value with the original source arity retained,
    agreeing with each target projection after its assigned substitution. -/
abbrev Relative := (sourceIndices shape source S space change).pullback
  (targetIndices shape displays source space projection)

abbrev matchingPart : Map (Relative shape displays source S space projection change) (matching shape displays source) :=
  (sourceIndices shape source S space change).pullbackProjection (targetIndices shape displays source space projection)

abbrev parameter : Map (Relative shape displays source S space projection change) (Q S) :=
  (sourceIndices shape source S space change).pullbackForget (targetIndices shape displays source space projection)

abbrev branch {i : shape.Node} (edge : shape.Edge source i) :=
  (matchingPart shape displays source S space projection change).thenMap (coordinate shape displays source edge)

theorem branch_over {i : shape.Node} (edge : shape.Edge source i) :
    (branch shape displays source S space projection change edge).thenMap (projection i) =
      (parameter shape displays source S space projection change).thenMap (change edge) :=
  Map.equal_of_apply_eq fun p => (congrFun p.property ⟨i, edge⟩).symm

variable (cone : Map S.E (matching shape displays source))
  (over : ∀ {i} (edge : shape.Edge source i),
    (cone.thenMap (coordinate shape displays source edge)).thenMap (projection i) = S.projection.thenMap (change edge))

/-- The full relative matching map has a source-arity coordinate even
    at a node with no proper outgoing arrows. -/
def joint : Map S.E (Relative shape displays source S space projection change) where
  apply p := ⟨(cone.apply p, S.projection.apply p),
    funext fun slot => (congrArg (fun map => map.apply p) (over slot.2)).symm⟩
  natural p sub := Subtype.ext (Prod.ext (cone.natural p sub) (S.projection.natural p sub))

theorem joint_parameter : (joint shape displays source S space projection change cone over).thenMap
    (parameter shape displays source S space projection change) = S.projection := rfl

private abbrev names := Product Globular.{u} (Q S)
private abbrev exterior := snd Globular.{u} (Q S)
private abbrev exteriorLine := constantLine (exterior S)

variable (downstream : Downstream shape displays source (names S))
  (fixed : ∀ {i} (edge : shape.Edge source i),
    (downstream.line edge).map (projection i) = constantLine ((exterior S).thenMap (change edge)))

private abbrev grouped := assemble shape displays source downstream

include fixed in
private theorem line_over {d : Nat} (point : (names S).At d) :
    (sourceIndices shape source S space change).apply ((exteriorLine S).value point) =
      (targetIndices shape displays source space projection).apply ((grouped shape displays source S downstream).value point) := by
  apply funext
  intro slot
  exact ((congrArg (fun line => line.value point) (fixed slot.2)).trans
    ((change slot.2).natural point.2 CubeSub.weaken)).symm

include fixed in
private theorem end_over (side : Bool) {d : Nat} (point : (names S).At d) :
    (sourceIndices shape source S space change).apply (((exteriorLine S).endpoint side).apply point) =
      (targetIndices shape displays source space projection).apply (((grouped shape displays source S downstream).endpoint side).apply point) :=
  funext fun slot => (congrArg (fun line => (line.endpoint side).apply point) (fixed slot.2)).symm

/-- Assemble the prescribed coherent motions and keep the source
    parameter constant along their whole joint line. -/
def line : NamedLine (names S) (Relative shape displays source S space projection change) where
  value p := ⟨((grouped shape displays source S downstream).value p, (exteriorLine S).value p),
    line_over shape displays source S space projection change downstream fixed p⟩
  natural p sub := Subtype.ext (Prod.ext ((grouped shape displays source S downstream).natural p sub)
    ((exteriorLine S).natural p sub))
  endpoint side := ⟨fun p => ⟨(((grouped shape displays source S downstream).endpoint side).apply p,
      ((exteriorLine S).endpoint side).apply p), end_over shape displays source S space projection change downstream fixed side p⟩,
    fun p sub => Subtype.ext (Prod.ext (((grouped shape displays source S downstream).endpoint side).natural p sub)
      (((exteriorLine S).endpoint side).natural p sub))⟩
  end_at p side := Subtype.ext (Prod.ext ((grouped shape displays source S downstream).end_at p side)
    ((exteriorLine S).end_at p side))

theorem line_parameter : (line shape displays source S space projection change downstream fixed).map
    (parameter shape displays source S space projection change) = exteriorLine S := rfl

theorem line_reads {i : shape.Node} (edge : shape.Edge source i) :
    (line shape displays source S space projection change downstream fixed).map
      (branch shape displays source S space projection change edge) = downstream.line edge :=
  assemble_reads shape displays source downstream edge

variable (before : Original S) (fits : Compatibility shape displays source S before cone downstream)

/-- Package the componentwise cap and wedge reads in the matching
    space over the actual source arity. -/
def target : SignatureNativeCheckedTorusMovingJoint.Target S before (joint shape displays source S space projection change cone over) where
  line := line shape displays source S space projection change downstream fixed
  starts := Map.equal_of_apply_eq fun p => Subtype.ext (Prod.ext
    (Subtype.ext (funext fun _ => funext fun edge => congrArg (fun name => name.apply p) (fits.starts edge)))
    (before.map.over p).symm)
  ends := Map.equal_of_apply_eq fun p => Subtype.ext (Prod.ext
    (Subtype.ext (funext fun _ => funext fun edge => congrArg (fun name => name.apply p) (fits.ends edge)))
    (congrArg (fun name => name.apply p) (selected_over S.reader)).symm)
  wedge p := Subtype.ext (Prod.ext (Subtype.ext (funext fun _ => funext fun edge => fits.wedge p edge))
    (congrArg (fun base => (Q S).restrict base CubeSub.weaken) (before.map.over ((atQ S wedgeIn).apply p))).symm)

variable (kan : Kan Cofibrations.original (joint shape displays source S space projection change cone over))

private abbrev intoRelative := joint shape displays source S space projection change cone over
private abbrev prescribed := target shape displays source S space projection change cone over downstream fixed before fits

abbrev lifted := SignatureNativeCheckedTorusMovingJoint.namedTrack S before
  (intoRelative shape displays source S space projection change cone over)
  (prescribed shape displays source S space projection change cone over downstream fixed before fits) kan

theorem lifted_start : (lifted shape displays source S space projection change cone over downstream fixed before fits kan).endpoint false =
    before.map.value :=
  SignatureNativeCheckedTorusMovingJoint.namedTrack_start S before
    (intoRelative shape displays source S space projection change cone over)
    (prescribed shape displays source S space projection change cone over downstream fixed before fits) kan

theorem lifted_seed (side : Bool) : (atQ S seedIn).thenMap
    ((lifted shape displays source S space projection change cone over downstream fixed before fits kan).endpoint side) =
    hornEnd S before side :=
  SignatureNativeCheckedTorusMovingJoint.namedTrack_seed S before
    (intoRelative shape displays source S space projection change cone over)
    (prescribed shape displays source S space projection change cone over downstream fixed before fits) kan side

theorem lifted_wedge {d : Nat} (point : (Product Wedge.{u} (Q S)).At d) :
    (lifted shape displays source S space projection change cone over downstream fixed before fits kan).value
      ((atQ S wedgeIn).apply point) = S.E.restrict ((originalWedge S before).apply point) CubeSub.weaken :=
  SignatureNativeCheckedTorusMovingJoint.namedTrack_wedge S before
    (intoRelative shape displays source S space projection change cone over)
    (prescribed shape displays source S space projection change cone over downstream fixed before fits) kan point

/-- The corrected source name keeps its original arity along the whole motion. -/
theorem lifted_parameter : (lifted shape displays source S space projection change cone over downstream fixed before fits kan).map
    S.projection = exteriorLine S :=
  (congrArg (fun value => value.map (parameter shape displays source S space projection change))
    (SignatureNativeCheckedTorusMovingJoint.namedTrack_projects S before
      (intoRelative shape displays source S space projection change cone over)
      (prescribed shape displays source S space projection change cone over downstream fixed before fits) kan)).trans
    (line_parameter shape displays source S space projection change downstream fixed)

/-- The lifted line reads each entire prescribed downstream line. -/
theorem lifted_branch {i : shape.Node} (edge : shape.Edge source i) :
    (lifted shape displays source S space projection change cone over downstream fixed before fits kan).map
      (cone.thenMap (coordinate shape displays source edge)) = downstream.line edge :=
  (congrArg (fun value => value.map (branch shape displays source S space projection change edge))
    (SignatureNativeCheckedTorusMovingJoint.namedTrack_projects S before
      (intoRelative shape displays source S space projection change cone over)
      (prescribed shape displays source S space projection change cone over downstream fixed before fits) kan)).trans
    (line_reads shape displays source S space projection change downstream fixed edge)

/-- The selected upper name lies on the actual source arity without a
    separate parameter-reconstruction hypothesis on the matching tuple. -/
abbrev selected := SignatureNativeCheckedTorusMovingJoint.selected S before
  (intoRelative shape displays source S space projection change cone over)
  (prescribed shape displays source S space projection change cone over downstream fixed before fits) kan
  (parameter shape displays source S space projection change) rfl rfl

theorem selected_branch {i : shape.Node} (edge : shape.Edge source i) :
    (selected shape displays source S space projection change cone over downstream fixed before fits kan).map.value.thenMap
      (cone.thenMap (coordinate shape displays source edge)) = (downstream.line edge).endpoint true :=
  (congrArg (fun name => name.thenMap (branch shape displays source S space projection change edge))
    (SignatureNativeCheckedTorusMovingJoint.selected_reads S before
      (intoRelative shape displays source S space projection change cone over)
      (prescribed shape displays source S space projection change cone over downstream fixed before fits) kan
      (parameter shape displays source S space projection change) rfl rfl)).trans
    (congrArg (fun value => value.endpoint true) (line_reads shape displays source S space projection change downstream fixed edge))

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusRelativeMatching
