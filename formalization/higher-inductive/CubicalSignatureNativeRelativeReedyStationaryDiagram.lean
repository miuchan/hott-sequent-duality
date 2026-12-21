import CubicalSignatureNativeRelativeReedyStationaryVertex
import CubicalSignatureNativeRelativeStationaryDiagram
import CubicalSignatureNativeRelativeReedyRoofDiagram

namespace NatCubical.Glue.Sections.SignatureNativeRelativeReedyStationaryDiagram

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativeSmallAttachmentModels (Model)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeRoofExteriorProfiles (category index)
open SignatureNativeReedyRoofBoundaryKan (complete chosen indices)
open SignatureNativeRelativeRoofRenaming (rawOriginal)
open SignatureNativeRelativeRoofRenderingMaps (Move prefixMove rawFamily)
open SignatureNativeRelativeReedyRoofRendering (BoundaryCase entry)
open SignatureNativeReedyRoofAugmentedProfile (augment toProfile moveFamily augment_move)
open SignatureNativeRelativeReedyStationaryVertex (vertex project_reads oldKan_heq)
open SignatureNativeRelativeStationaryMaps (Edge)
open SignatureNativeSmallAttachmentRoofConnector (Marks)
open SignatureNativeRelativeKanSmallness (Small SmallAt)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownOutgoingMatchingKan (Assoc)
open OperationalHypercovers (Cocycle)

universe u

noncomputable section

private theorem retag_preserves {A B C D : Context.{u}} {first first' : Map A C} {next next' : Map B D}
    {change : Map C D} {f : FamilyMap first next change} {g : FamilyMap first' next' change}
    {kanA : Kan Cofibrations.original first} {kanB : Kan Cofibrations.original next}
    {kanA' : Kan Cofibrations.original first'} {kanB' : Kan Cofibrations.original next'}
    (a : first = first') (b : next = next') (aKan : HEq kanA kanA') (bKan : HEq kanB kanB')
    (same : f.value = g.value) (known : g.Preserves kanA' kanB') : f.Preserves kanA kanB := by
  cases a
  cases b
  cases aKan
  cases bKan
  have exactMap : f = g := FamilyMap.equal_of_value_eq fun point => congrArg (fun map => map.apply point) same
  cases exactMap
  intro d box ok
  exact known box ok

variable {K : Context.{u}} {P : Prefix K} (arity : Shape P.paths) (cell : Context.{u})
  {X Y : Model (attachment arity cell)}
  (shape : BrownDiagramMatching.Shape (category arity cell X Y)) (assoc : Assoc shape) (cut extra : Nat)
  (bound : ∀ i, shape.rank i < cut+extra)
  (coverage : ∀ i, cut ≤ shape.rank i → BoundaryCase arity cell shape assoc cut extra i (bound i))

private abbrev sourceName (i : shape.Node) := rawOriginal arity cell (entry arity cell shape cut extra bound i).unit

local notation "Raw" => complete arity cell shape cut extra
local notation "Aug" => augment arity cell shape assoc cut extra bound coverage

/-- Complete name trajectories over the actual augmented parameters,
    with the literal strict predecessor equations. -/
structure Lines where
  line : ∀ i, RelativeMapHomotopy ((sourceName arity cell shape cut extra bound i).thenMap (Aug i).value) (Aug i).value
  starts : ∀ i, ((line i).atEnd false).value = sourceName arity cell shape cut extra bound i
  natural : ∀ {i j} (edge : shape.Edge i j) {d} (point : ((attachment arity cell).total (shape.sort i).apex.old).At d),
    ((Raw).move edge (bound i) (bound j)).apply ((line i).line point) =
      (line j).line (((attachment arity cell).map (shape.arrow edge).value.old).value.apply point)

variable (left : ∀ j, shape.rank j < cut →
  (shape.sort j).left.display.value.Preserves (shape.sort j).apex.family.kan X.family.kan)
  (right : ∀ j, shape.rank j < cut →
    (shape.sort j).right.display.value.Preserves (shape.sort j).apex.family.kan Y.family.kan)
  (edgeKan : ∀ {j k : shape.Node} (edge : shape.Edge j k), shape.rank j < cut →
    (shape.arrow edge).value.display.value.Preserves (shape.sort j).apex.family.kan (shape.sort k).apex.family.kan)
  (smallArity : ∀ old : P.models.Obj, Small.{u} (arity.space old))
  (smallSlots : ∀ j, SmallAt.{u} (Σ k, shape.Edge j k))
  (L : Lines arity cell shape assoc cut extra bound coverage)

abbrev node (i : shape.Node) := vertex arity cell shape assoc cut extra left right (@edgeKan) smallArity smallSlots
  bound coverage i (L.line i) (L.starts i)

local notation "V" => node arity cell shape assoc cut extra bound coverage left right (@edgeKan) smallArity smallSlots L

private theorem projection_eq (i : shape.Node) :
    SignatureNativeRelativeStationaryRoof.sourceProject arity cell ((V i).over) ((V i).profile) =
      (entry arity cell shape cut extra bound i).over :=
  project_reads arity cell shape assoc cut extra left right (@edgeKan) smallArity smallSlots bound coverage i (L.line i) (L.starts i)

variable {i j : shape.Node} (edge : shape.Edge i j)

private def rawEdge : Move arity cell (shape.arrow edge)
    (SignatureNativeRelativeStationaryRoof.sourceProject arity cell (V i).over (V i).profile)
    (SignatureNativeRelativeStationaryRoof.sourceProject arity cell (V j).over (V j).profile) (V i).seed (V j).seed where
  value := (Raw).move edge (bound i) (bound j)
  pair := (congrArg ((Raw).move edge (bound i) (bound j)).thenMap
    (projection_eq arity cell shape assoc cut extra bound coverage left right (@edgeKan) smallArity smallSlots L j)).trans
    (((Raw).over edge (bound i) (bound j)).trans
      (congrArg (fun move => move.thenMap (SignatureNativeRoofExteriorProfiles.move arity cell (shape.arrow edge)))
        (projection_eq arity cell shape assoc cut extra bound coverage left right (@edgeKan) smallArity smallSlots L i)).symm)
  seed := (Raw).natural edge (bound i) (bound j)

private theorem raw_preserves : (rawFamily arity cell (shape.arrow edge)
    (rawEdge arity cell shape assoc cut extra bound coverage left right (@edgeKan) smallArity smallSlots L edge)).Preserves
    (V i).oldKan (V j).oldKan := by
  exact retag_preserves (congrArg (fun move => move.thenMap (index arity cell (shape.sort i)))
      (projection_eq arity cell shape assoc cut extra bound coverage left right (@edgeKan) smallArity smallSlots L i))
    (congrArg (fun move => move.thenMap (index arity cell (shape.sort j)))
      (projection_eq arity cell shape assoc cut extra bound coverage left right (@edgeKan) smallArity smallSlots L j))
    (oldKan_heq arity cell shape assoc cut extra left right (@edgeKan) smallArity smallSlots bound coverage i (L.line i) (L.starts i))
    (oldKan_heq arity cell shape assoc cut extra left right (@edgeKan) smallArity smallSlots bound coverage j (L.line j) (L.starts j)) rfl
    (fun box ok => SignatureNativeReedyRoofBoundaryKan.preserves arity cell shape cut left right (@edgeKan)
      extra edge (bound i) (bound j) box ok)

/-- The original relative refinement acts naturally on the entire
    augmented path, with its actual old Kan operations. -/
def reedyEdge : Edge (V i) (V j) where
  original := shape.arrow edge
  raw := rawEdge arity cell shape assoc cut extra bound coverage left right (@edgeKan) smallArity smallSlots L edge
  indices := moveFamily arity cell shape assoc cut extra bound coverage edge
  along := ⟨(Raw).move edge (bound i) (bound j), fun point =>
    (congrArg (fun move => move.apply point) (augment_move arity cell shape assoc cut extra bound coverage edge)).symm⟩
  reads := rfl
  preserves := raw_preserves arity cell shape assoc cut extra bound coverage left right (@edgeKan) smallArity smallSlots L edge
  natural point := L.natural edge point

/-- The actual entire common roof diagram. Both endpoints and their
    marked comparison transformations have the original strict shape. -/
def diagram : SignatureNativeRelativeStationaryDiagram.Data arity cell shape where
  vertex := V
  move := fun edge => reedyEdge arity cell shape assoc cut extra bound coverage left right (@edgeKan) smallArity smallSlots L edge
  old_comp {i _ k} first next := congrArg (fun f : (category arity cell X Y).Hom (shape.sort i) (shape.sort k) => f.value.old)
    (shape.arrow_compose first next)
  raw_comp {i j k} first next := ((Raw).comp first next (bound i) (bound j) (bound k)).symm

section ReadBack

local notation "S" => diagram arity cell shape assoc cut extra bound coverage left right (@edgeKan) smallArity smallSlots L
local notation "Finished" => SignatureNativeRelativeReedyRoofDiagram.completedShape arity cell shape assoc cut extra
  left right (@edgeKan) smallArity smallSlots bound coverage

abbrev lower := SignatureNativeRelativeStationaryDiagram.endpoints S false

theorem lower_roof (j : shape.Node) : (lower arity cell shape assoc cut extra bound coverage left right (@edgeKan) smallArity smallSlots L).sort j =
    (Finished).sort j :=
  SignatureNativeRelativeReedyStationaryVertex.lower arity cell shape assoc cut extra left right (@edgeKan)
    smallArity smallSlots bound coverage j (L.line j) (L.starts j)

private theorem conjugate_heq {A A' B B' U W : Context.{u}} {read : Map A U} {read' : Map A' U}
    {write : Map W B} {write' : Map W B'} (sameA : A = A') (sameB : B = B') (move : Map U W)
    (sameRead : HEq read read') (sameWrite : HEq write write') :
    HEq ((read.thenMap move).thenMap write) ((read'.thenMap move).thenMap write') := by
  cases sameA
  cases sameB
  cases eq_of_heq sameRead
  cases eq_of_heq sameWrite
  rfl

private theorem refine_heq {firstSource firstTarget nextSource nextTarget : (category arity cell X Y).Obj}
    {first : (category arity cell X Y).Hom firstSource firstTarget} {next : (category arity cell X Y).Hom nextSource nextTarget}
    (one : firstSource = nextSource) (two : firstTarget = nextTarget)
    (earlier : HEq first.value.old next.value.old) (whole : HEq first.value.value next.value.value) : HEq first next := by
  cases one
  cases two
  exact heq_of_eq (Cocycle.Refinement.ext (@Marks K P arity cell)
    (SignatureNativeSmallAttachmentModels.Arrow.ext (eq_of_heq earlier) (eq_of_heq whole)))

abbrev conjugationRead := @conjugate_heq
abbrev refinementRead := @refine_heq

theorem lower_arrow : HEq ((lower arity cell shape assoc cut extra bound coverage left right (@edgeKan) smallArity smallSlots L).arrow edge)
    ((Finished).arrow edge) :=
  refine_heq arity cell
    (lower_roof arity cell shape assoc cut extra bound coverage left right (@edgeKan) smallArity smallSlots L i)
    (lower_roof arity cell shape assoc cut extra bound coverage left right (@edgeKan) smallArity smallSlots L j) HEq.rfl
    (conjugate_heq
      (congrArg (fun roof : (category arity cell X Y).Obj => roof.apex.total)
        (lower_roof arity cell shape assoc cut extra bound coverage left right (@edgeKan) smallArity smallSlots L i))
      (congrArg (fun roof : (category arity cell X Y).Obj => roof.apex.total)
        (lower_roof arity cell shape assoc cut extra bound coverage left right (@edgeKan) smallArity smallSlots L j))
      ((Raw).move edge (bound i) (bound j))
      (SignatureNativeRelativeReedyStationaryVertex.decode_reads arity cell shape assoc cut extra left right (@edgeKan)
        smallArity smallSlots bound coverage i (L.line i) (L.starts i))
      (SignatureNativeRelativeReedyStationaryVertex.encode_reads arity cell shape assoc cut extra left right (@edgeKan)
        smallArity smallSlots bound coverage j (L.line j) (L.starts j)))

theorem kept_common (i : shape.Node) (hit : shape.rank i < cut) :
    (SignatureNativeRelativeStationaryDiagram.common S).sort i = shape.sort i :=
  SignatureNativeRelativeReedyStationaryVertex.kept_common arity cell shape assoc cut extra left right (@edgeKan)
    smallArity smallSlots bound coverage i (L.line i) (L.starts i) hit

theorem kept_end (i : shape.Node) (hit : shape.rank i < cut) (side : Bool) :
    (SignatureNativeRelativeStationaryDiagram.endpoints S side).sort i = shape.sort i :=
  SignatureNativeRelativeReedyStationaryVertex.kept_end arity cell shape assoc cut extra left right (@edgeKan)
    smallArity smallSlots bound coverage i (L.line i) (L.starts i) hit side

theorem kept_comparison (i : shape.Node) (hit : shape.rank i < cut) (side : Bool) :
    HEq (SignatureNativeRelativeStationaryDiagram.evaluation S side i) ((category arity cell X Y).id (shape.sort i)) :=
  SignatureNativeRelativeReedyStationaryVertex.kept_evaluation arity cell shape assoc cut extra left right (@edgeKan)
    smallArity smallSlots bound coverage i (L.line i) (L.starts i) hit side

theorem kept_end_arrow (hit : shape.rank i < cut) (side : Bool) :
    HEq ((SignatureNativeRelativeStationaryDiagram.endpoints S side).arrow edge) (shape.arrow edge) :=
  let known := kept_end arity cell shape assoc cut extra bound coverage left right (@edgeKan) smallArity smallSlots L
  (refine_heq arity cell ((known i hit side).trans (known i hit false).symm)
    ((known j (Nat.lt_trans (shape.descends edge) hit) side).trans (known j (Nat.lt_trans (shape.descends edge) hit) false).symm)
    HEq.rfl HEq.rfl).trans ((lower_arrow arity cell shape assoc cut extra bound coverage left right (@edgeKan) smallArity smallSlots L edge).trans
      (SignatureNativeRelativeReedyRoofDiagram.kept_arrow arity cell shape assoc cut extra left right (@edgeKan)
        smallArity smallSlots bound coverage edge hit))

private theorem compareTwice {J : PrincipalMatching.SortCategory} {a b a' b' a'' b'' : J.Obj}
    {f : J.Hom a b} {g : J.Hom a' b'} {first : J.Hom a a'} {next : J.Hom b b'}
    (one : a = a'') (two : b = b'') (one' : a' = a'') (two' : b' = b'')
    (lid : HEq first (J.id a'')) (rid : HEq next (J.id b''))
    (natural : J.thenDo f next = J.thenDo first g) : HEq f g := by
  cases one
  cases two
  cases one'
  cases two'
  cases eq_of_heq lid
  cases eq_of_heq rid
  exact heq_of_eq ((J.then_id f).symm.trans (natural.trans (J.id_then g)))

abbrev naturalIdentityRead := @compareTwice

/-- Every edge of the common diagram on the fixed boundary is the
    original edge, using the two exact identity comparison components. -/
theorem kept_common_arrow (hit : shape.rank i < cut) :
    HEq ((SignatureNativeRelativeStationaryDiagram.common S).arrow edge) (shape.arrow edge) :=
  let commonAt := kept_common arity cell shape assoc cut extra bound coverage left right (@edgeKan) smallArity smallSlots L
  let endAt := kept_end arity cell shape assoc cut extra bound coverage left right (@edgeKan) smallArity smallSlots L
  let cmp := kept_comparison arity cell shape assoc cut extra bound coverage left right (@edgeKan) smallArity smallSlots L
  let next := Nat.lt_trans (shape.descends edge) hit
  (compareTwice (commonAt i hit) (commonAt j next) (endAt i hit false) (endAt j next false) (cmp i hit false) (cmp j next false)
    (SignatureNativeRelativeStationaryDiagram.evaluation_natural S edge false)).trans
    (kept_end_arrow arity cell shape assoc cut extra bound coverage left right (@edgeKan) smallArity smallSlots L edge hit false)

end ReadBack

end
end NatCubical.Glue.Sections.SignatureNativeRelativeReedyStationaryDiagram
