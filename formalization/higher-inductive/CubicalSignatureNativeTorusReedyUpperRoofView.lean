import CubicalSignatureNativeReedyRoofSelection
import CubicalSignatureNativeReedyStationaryDiagram
import CubicalSignatureNativeCheckedTorusRecordedRoofView

namespace NatCubical.Glue.Sections.SignatureNativeTorusReedyUpperRoofView

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeCheckedTorusFifthStrict.Native (diagram)
open SignatureNativeCheckedTorusRecordedArrows (RecordedModel)
open SignatureNativeCheckedTorusRecordedGlobal (global)
open SignatureNativeCheckedTorusRecordedRoofView (geometric)
open SignatureNativeCheckedTorusRoofRetag (nativeLeg_family)
open SignatureNativeCheckedTorusShapeKanBridge (recovered_family)
open SignatureNativeExteriorStationaryRoof (endModel)
open SignatureNativeReedyStationaryDiagram (Lines vertex ends lower_roof lower_arrow)
open SignatureNativeRelativeKanSmallness (Small SmallAt)
open SignatureNativeReedyRoofCompletion (roof)
open SignatureNativeReedyRoofSelection (selectedRoof selectedRefinement)
open SignatureNativeSmallAttachmentRoofConnector (Roof Marks)
open SignatureNativeSmallAttachmentModels (Model Arrow)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeTorusRecordedModels (Globular)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open OperationalHypercovers (Cocycle)

universe u

noncomputable section

section Geometry

variable {K : Context.{u}} {P : Prefix K} {arity : Shape P.paths} {cell : Context.{u}}
  {A A' B B' : Model (attachment arity cell)} {first : Arrow A B} {next : Arrow A' B'}

private theorem arrow_eq (source : A = A') (target : B = B') (display : HEq first.display next.display) : HEq first next := by
  cases source
  cases target
  have reads := eq_of_heq display
  exact heq_of_eq (Arrow.ext (congrArg (fun part => part.old) reads) (congrArg (fun part => part.value.value) reads))

variable {X Y : Model (attachment arity cell)} {R T : Roof arity cell (X := X) (Y := Y)}

private theorem roof_left (same : R = T) : HEq R.left.display T.left.display := by cases same; rfl
private theorem roof_right (same : R = T) : HEq R.right.display T.right.display := by cases same; rfl

private theorem roof_eq (same : R.apex = T.apex) (left : HEq R.left.display T.left.display)
    (right : HEq R.right.display T.right.display) : R = T := by
  have l := arrow_eq (first := R.left) (next := T.left) same rfl left
  have r := arrow_eq (first := R.right) (next := T.right) same rfl right
  cases R
  cases T
  cases same
  cases eq_of_heq l
  cases eq_of_heq r
  rfl

variable {R' T' : Roof arity cell (X := X) (Y := Y)}
  {f : Cocycle.Refinement (@Marks K P arity cell) R T} {g : Cocycle.Refinement (@Marks K P arity cell) R' T'}

theorem edge_display (source : R = R') (target : T = T') (same : HEq f g) :
    HEq f.value.display g.value.display := by
  cases source
  cases target
  cases eq_of_heq same
  rfl

theorem edge_eq (source : R = R') (target : T = T') (same : HEq f.value.display g.value.display) : HEq f g := by
  cases source
  cases target
  exact heq_of_eq (Cocycle.Refinement.ext (@Marks K P arity cell)
    (eq_of_heq (arrow_eq (first := f.value) (next := g.value) rfl rfl same)))

end Geometry

variable {K : Context.{u}} {P : Prefix K} {scope : Scope.{u}} (site : Site P.paths scope)
  (host : Host.{u}) (converts : Reflexive host)

attribute [local irreducible] SignatureNativeCheckedTorusFifthModels.checkedReader
attribute [local irreducible] SignatureNativeCheckedTorusFifthStrict.Native.diagram
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

private abbrev D := @diagram K P scope site host (@converts)

variable (X Y : RecordedModel (D site host converts))

private abbrev geoX := (@global K P scope site host (@converts)).obj X
private abbrev geoY := (@global K P scope site host (@converts)).obj Y

variable (input : BrownDiagramMatching.Shape (SignatureNativeRoofExteriorProfiles.category site.input Globular.{u}
    (geoX site host converts X) (geoY site host converts Y)))
  (rank : Nat) (bounded : ∀ i, input.rank i < rank)
  (smallArity : ∀ old : P.models.Obj, Small.{u} (site.input.space old))
  (smallSlots : ∀ i, SmallAt.{u} (Σ j, input.Edge i j))
  (motion : Lines site.input Globular.{u} input rank bounded smallArity smallSlots)

private abbrev displayRoof (i : input.Node) := roof site.input Globular.{u} input rank bounded smallArity smallSlots i
private abbrev recordedRoof (i : input.Node) := selectedRoof site host converts X Y input rank bounded smallArity smallSlots i

/-- The exact geometric rendering of the original recorded upper roof. -/
abbrev shown (i : input.Node) := (geometric site host converts X Y).obj
  (recordedRoof site host converts X Y input rank bounded smallArity smallSlots i)

private theorem shown_left (i : input.Node) :
    HEq (shown site host converts X Y input rank bounded smallArity smallSlots i).left.display
      (displayRoof site host converts X Y input rank bounded smallArity smallSlots i).left.display :=
  let R := displayRoof site host converts X Y input rank bounded smallArity smallSlots i
  @nativeLeg_family K P scope site host (@converts) R.apex X R.left

private theorem shown_right (i : input.Node) :
    HEq (shown site host converts X Y input rank bounded smallArity smallSlots i).right.display
      (displayRoof site host converts X Y input rank bounded smallArity smallSlots i).right.display :=
  let R := displayRoof site host converts X Y input rank bounded smallArity smallSlots i
  @nativeLeg_family K P scope site host (@converts) R.apex Y R.right

/-- Once the upper physical name is read exactly, the entire raw upper
    roof equals the rendering of the selected recorded roof. -/
theorem upper (i : input.Node)
    (name : (endModel (vertex motion i) true) = (shown site host converts X Y input rank bounded smallArity smallSlots i).apex) :
    (ends motion true).sort i = shown site host converts X Y input rank bounded smallArity smallSlots i :=
  roof_eq name
    (HEq.rfl.trans ((roof_left (lower_roof motion i)).trans
      (shown_left site host converts X Y input rank bounded smallArity smallSlots i).symm))
    (HEq.rfl.trans ((roof_right (lower_roof motion i)).trans
      (shown_right site host converts X Y input rank bounded smallArity smallSlots i).symm))

theorem shown_edge {i j : input.Node} (edge : input.Edge i j) :
    HEq ((geometric site host converts X Y).map
      (selectedRefinement site host converts X Y input rank bounded smallArity smallSlots edge)).value.display
      (SignatureNativeReedyRoofCompletion.map site.input Globular.{u} input rank bounded smallArity smallSlots edge).value.display :=
  let first := displayRoof site host converts X Y input rank bounded smallArity smallSlots i
  let next := displayRoof site host converts X Y input rank bounded smallArity smallSlots j
  @recovered_family K P scope site host (@converts) first.apex next.apex
    (SignatureNativeReedyRoofCompletion.map site.input Globular.{u} input rank bounded smallArity smallSlots edge).value


end
end NatCubical.Glue.Sections.SignatureNativeTorusReedyUpperRoofView
