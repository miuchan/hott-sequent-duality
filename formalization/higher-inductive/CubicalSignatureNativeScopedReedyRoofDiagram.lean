import CubicalSignatureNativeScopedReedyRoofRendering
import CubicalSignatureNativeRelativeReedyRoofDiagram

namespace NatCubical.Glue.Sections.SignatureNativeScopedReedyRoofDiagram

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativeSmallAttachmentModels (Model)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeRoofExteriorProfiles (category)
open SignatureNativeReedyRoofBoundaryKan (start complete)
open SignatureNativeRelativeReedyReplacement (freeRelative)
open SignatureNativeRelativeReedyRoofRendering (BoundaryCase)
open SignatureNativeScopedReedyRoofRendering (entry atNode operation kept_encode)
open SignatureNativeRelativeRoofRenderingMaps (Move prefixMove rawFamily)
open SignatureNativeRelativeReedyRoofDiagram
  (entryUnitRead composeIdentityRead refinementIdentityRead naturalIdentity)
open SignatureNativeRelativeKanSmallness (Small SmallAt)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownOutgoingMatchingKan (Assoc)

universe u

noncomputable section

variable {K : Context.{u}} {P : Prefix K} (arity : Shape P.paths) (cell : Context.{u})
  {X Y : Model (attachment arity cell)}
  (shape : BrownDiagramMatching.Shape (category arity cell X Y)) (assoc : Assoc shape) (cut extra : Nat)
  (thin : ∀ {j k : shape.Node}, Subsingleton (shape.Edge j k))
  (bound : ∀ i, shape.rank i < cut+extra)
  (coverage : ∀ i, cut ≤ shape.rank i → BoundaryCase arity cell shape assoc cut extra i (bound i))
  (smallArity : ∀ old : P.models.Obj, Small.{u} (arity.space old))
  (smallSlots : ∀ j, SmallAt.{u} (Σ k, shape.Edge j k))

local notation "Now" => entry arity cell shape cut extra bound
local notation "Render" => atNode arity cell shape assoc cut extra (@thin) bound coverage smallArity smallSlots
local notation "Raw" => complete arity cell shape cut extra

abbrev roof (i : shape.Node) :=
  SignatureNativeScopedReedyRoofRendering.roof arity cell shape assoc cut extra (@thin) bound coverage smallArity smallSlots i

local notation "Roof" => roof arity cell shape assoc cut extra (@thin) bound coverage smallArity smallSlots

/-- The insertion of the old name yields a strict marked refinement from
    the original object into its scoped completion. -/
abbrev lower (i : shape.Node) :=
  SignatureNativeRelativeRoofRendering.refinement arity cell (Now i).unit (Now i).index (Render i)

local notation "Lower" => lower arity cell shape assoc cut extra (@thin) bound coverage smallArity smallSlots

variable {i j : shape.Node} (edge : shape.Edge i j)

abbrev rawMove := prefixMove arity cell Raw edge (bound i) (bound j)

local notation "RawMove" => rawMove arity cell shape cut extra bound

/-- The scoped completion arrow retains both original exterior triangles
    even when the original arrow does not preserve every chosen filling. -/
def map : (category arity cell X Y).Hom (Roof i) (Roof j) :=
  SignatureNativeRelativeRoofRenderingMaps.map arity cell (Render i) (Render j) (shape.arrow edge) (RawMove edge)

local notation "MoveRoof" => map arity cell shape assoc cut extra (@thin) bound coverage smallArity smallSlots

local notation "Augment" => SignatureNativeReedyRoofAugmentedProfile.augment arity cell shape assoc cut extra bound coverage
local notation "MoveParameter" => SignatureNativeReedyRoofAugmentedProfile.moveFamily arity cell shape assoc cut extra bound coverage

def castBox {E A : Context.{u}} {first next : Map E A} (same : first = next)
    {d : Nat} (box : Box first d) : Box next d := same ▸ box

theorem castBox_extent {E A : Context.{u}} {first next : Map E A} (same : first = next)
    {d : Nat} (box : Box first d) : (castBox same box).extent = box.extent := by
  cases same
  rfl

private theorem firstBox_of_read {E Q A : Context.{u}} {over : Map E A} {parameter : Map Q A} {augment : Map E Q}
    (same : over = augment.thenMap parameter) (actual : FamilyMap over parameter (Map.identityMap _))
    (values : actual.value = augment) {d : Nat} (box : Box over d) :
    DependentSum.firstBox (first := parameter) (second := augment) (castBox same box) = actual.mapBox box := by
  cases same
  have read : actual = DependentSum.projectsFirst parameter augment :=
    FamilyMap.equal_of_value_eq fun point => congrArg (fun map => map.apply point) values
  cases read
  rfl

/-- The first box of the scoped dependent composition is exactly the
    actual input box projected into the augmented parameter. -/
theorem augmented_first_box (vertex : shape.Node) {d : Nat}
    (box : Box (SignatureNativeReedyRoofAugmentedProfile.inputOver arity cell shape cut extra bound vertex) d) :
    let kind := SignatureNativeReedyRoofAugmentedProfile.kind arity cell shape assoc cut extra bound coverage vertex
    let read := SignatureNativeReedyScopedRoofOperations.chosen_reads arity cell shape assoc cut extra bound vertex kind
    DependentSum.firstBox (castBox read.symm box) = (Augment vertex).mapBox box :=
  firstBox_of_read (SignatureNativeReedyScopedRoofOperations.chosen_reads arity cell shape assoc cut extra bound vertex
    (SignatureNativeReedyRoofAugmentedProfile.kind arity cell shape assoc cut extra bound coverage vertex)).symm
    (Augment vertex) rfl box

/-- Projecting an actual composition request to its augmented parameter
    commutes with the exact changes of both the roof and its parameter. -/
theorem augmented_box {d : Nat}
    (box : Box (SignatureNativeReedyRoofAugmentedProfile.inputOver arity cell shape cut extra bound i) d) :
    (MoveParameter edge).mapBox ((Augment i).mapBox box) =
      (Augment j).mapBox ((rawFamily arity cell (shape.arrow edge) (RawMove edge)).mapBox box) := by
  let physical := rawFamily arity cell (shape.arrow edge) (RawMove edge)
  have across : (Augment i).thenFamily (MoveParameter edge) = physical.thenFamily (Augment j) :=
    FamilyMap.equal_of_value_eq fun point => congrArg (fun map => map.apply point)
      (SignatureNativeReedyRoofAugmentedProfile.augment_move arity cell shape assoc cut extra bound coverage edge)
  exact (FamilyMap.mapBox_then (Augment i) (MoveParameter edge) box).trans
    ((congrArg (fun map => map.mapBox box) across).trans (FamilyMap.mapBox_then physical (Augment j) box).symm)

theorem map_decode :
    (MoveRoof edge).value.value.thenMap (Render j).chart.decode.value =
      (Render i).chart.decode.value.thenMap ((Raw).move edge (bound i) (bound j)) :=
  SignatureNativeRelativeRoofRenderingMaps.map_decode arity cell
    (Render i) (Render j) (shape.arrow edge) (RawMove edge)

/-- Read an individual raw composition equation on the literal reified
    edge. The chart decodes the input box in all of its cubical degrees. -/
theorem preserves_at {d : Nat} (box : Box (Roof i).apex.project d)
    (ok : Cofibrations.original.allows box.extent)
    (keeps :
      let move := rawFamily arity cell (shape.arrow edge) (RawMove edge)
      let rawBox := (Render i).chart.decode.mapBox box
      move.value.apply ((operation arity cell shape assoc cut extra (@thin) bound coverage i).compose rawBox ok) =
        (operation arity cell shape assoc cut extra (@thin) bound coverage j).compose (move.mapBox rawBox) ok) :
    (MoveRoof edge).value.value.apply ((Roof i).apex.family.kan.compose box ok) =
      (Roof j).apex.family.kan.compose ((MoveRoof edge).value.display.value.mapBox box) ok :=
  SignatureNativeRelativeRoofRenderingMaps.map_preserves_at arity cell (Render i) (Render j)
    (shape.arrow edge) (RawMove edge) box ok keeps

theorem lower_natural :
    (category arity cell X Y).thenDo (Lower i) (MoveRoof edge) =
      (category arity cell X Y).thenDo (shape.arrow edge) (Lower j) :=
  SignatureNativeRelativeRoofRenderingMaps.refinement_natural arity cell
    (Render i) (Render j) (shape.arrow edge) (RawMove edge)

section Composition

variable {k : shape.Node} (next : shape.Edge j k)

private theorem compose_of {overall : (category arity cell X Y).Hom (shape.sort i) (shape.sort k)}
    (whole : Move arity cell overall (Now i).over (Now k).over (Now i).unit (Now k).unit)
    (refines : overall = (category arity cell X Y).thenDo (shape.arrow edge) (shape.arrow next))
    (reads : whole.value = (RawMove edge).value.thenMap (RawMove next).value) :
    SignatureNativeRelativeRoofRenderingMaps.map arity cell (Render i) (Render k) overall whole =
      (category arity cell X Y).thenDo (MoveRoof edge) (MoveRoof next) := by
  cases refines
  exact SignatureNativeRelativeRoofRenderingMaps.map_comp arity cell (Render i) (Render j) (Render k)
    (shape.arrow edge) (shape.arrow next) (RawMove edge) (RawMove next) whole reads

theorem map_comp :
    MoveRoof (shape.compose edge next) = (category arity cell X Y).thenDo (MoveRoof edge) (MoveRoof next) :=
  compose_of arity cell shape assoc cut extra (@thin) bound coverage smallArity smallSlots edge next
    (RawMove (shape.compose edge next)) (shape.arrow_compose edge next)
    ((Raw).comp edge next (bound i) (bound j) (bound k)).symm

end Composition

/-- A strict diagram of actual marked roofs with the original ranks and
    arrows. Its construction uses no preservation premise on the boundary. -/
def completedShape : BrownDiagramMatching.Shape (category arity cell X Y) where
  Node := shape.Node
  sort := Roof
  rank := shape.rank
  Edge := shape.Edge
  arrow := MoveRoof
  compose := shape.compose
  arrow_compose first next := map_comp arity cell shape assoc cut extra (@thin) bound coverage smallArity smallSlots first next
  descends := shape.descends

theorem kept_roof (i : shape.Node) (hit : shape.rank i < cut) : Roof i = shape.sort i :=
  SignatureNativeScopedReedyRoofRendering.kept_roof arity cell shape assoc cut extra (@thin) bound coverage smallArity smallSlots i hit

/-- The marked refinement is the identity at every retained vertex. -/
theorem kept_lower (i : shape.Node) (hit : shape.rank i < cut) :
    HEq (Lower i) ((category arity cell X Y).id (shape.sort i)) := by
  have same := kept_roof arity cell shape assoc cut extra (@thin) bound coverage smallArity smallSlots i hit
  have rawRead : Now i = (start arity cell shape cut).entry i hit :=
    SignatureNativeReedyBoundaryCompletion.boundary_entry freeRelative (start arity cell shape cut) extra i hit
  have valueRead : (Now i).total = (shape.sort i).apex.total :=
    congrArg SignatureNativeRelativeReedyReplacement.Entry.total rawRead
  have reifiedRead : (Roof i).apex.total = (shape.sort i).apex.total :=
    congrArg (fun r : (category arity cell X Y).Obj => r.apex.total) same
  exact refinementIdentityRead arity cell same (Lower i) HEq.rfl
    (composeIdentityRead valueRead reifiedRead (entryUnitRead arity cell shape rawRead)
      (kept_encode arity cell shape assoc cut extra (@thin) bound coverage smallArity smallSlots i hit))

/-- All original strict arrows on the retained boundary are fixed exactly. -/
theorem kept_arrow (hit : shape.rank i < cut) : HEq (MoveRoof edge) (shape.arrow edge) :=
  let next := Nat.lt_trans (shape.descends edge) hit
  naturalIdentity arity cell
    (kept_roof arity cell shape assoc cut extra (@thin) bound coverage smallArity smallSlots i hit)
    (kept_roof arity cell shape assoc cut extra (@thin) bound coverage smallArity smallSlots j next)
    (shape.arrow edge) (MoveRoof edge) (Lower i) (Lower j)
    (kept_lower arity cell shape assoc cut extra (@thin) bound coverage smallArity smallSlots i hit)
    (kept_lower arity cell shape assoc cut extra (@thin) bound coverage smallArity smallSlots j next)
    (lower_natural arity cell shape assoc cut extra (@thin) bound coverage smallArity smallSlots edge)

end
end NatCubical.Glue.Sections.SignatureNativeScopedReedyRoofDiagram
