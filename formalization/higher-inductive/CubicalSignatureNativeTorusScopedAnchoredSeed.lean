import CubicalSignatureNativeReedyScopedAnchorKan
import CubicalSignatureNativeScopedReedyRoofComposition
import CubicalSignatureNativeTorusAnchoredSeed

namespace NatCubical.Glue.Sections.SignatureNativeTorusScopedAnchoredSeed

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeSmallAttachmentModels (Model)
open SignatureNativeRoofExteriorProfiles (category Profile index move carriers profiles requests request)
open SignatureNativeRelativeReedyReplacement (Entry predecessorShape freeRelative)
open SignatureNativeReedyRoofBoundaryKan (start complete)
open SignatureNativeReedyAugmentedProfile (Case forget augment_forget augment_read)
open SignatureNativeReedyAugmentedBoundaryReads (anchorCoordinate anchor_self)
open SignatureNativeRelativeReedyRoofRendering (BoundaryCase)
open SignatureNativeRelativeRoofRenderingMaps (Move prefixMove rawFamily)
open SignatureNativeScopedReedyRoofRendering (entry atNode operation roof)
open SignatureNativeRelativeKanSmallness (Small SmallAt)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownOutgoingMatchingKan (Assoc)
open BrownBoundaryAnchor (Cone)

set_option quotPrecheck false

universe u

noncomputable section

section Refine

variable {K : Context.{u}} {P : Prefix K} (arity : Shape P.paths) (cell : Context.{u})
  {X Y : Model (attachment arity cell)}
  (shape : BrownDiagramMatching.Shape (category arity cell X Y)) (assoc : Assoc shape) (cut extra : Nat)
  (thin : ∀ {j k : shape.Node}, Subsingleton (shape.Edge j k))
  (bound : ∀ i, shape.rank i < cut+extra)
  (coverage : ∀ i, cut ≤ shape.rank i → BoundaryCase arity cell shape assoc cut extra i (bound i))
  (smallArity : ∀ old : P.models.Obj, Small.{u} (arity.space old))
  (smallSlots : ∀ j, SmallAt.{u} (Σ k, shape.Edge j k))
  {i : shape.Node} (cone : Cone (predecessorShape (complete arity cell shape cut extra) assoc (Nat.le_of_lt (bound i))) cut)

local notation "Raw" => complete arity cell shape cut extra
local notation "Now" => entry arity cell shape cut extra bound
local notation "Render" => atNode arity cell shape assoc cut extra (@thin) bound coverage smallArity smallSlots
local notation "Roof" => roof arity cell shape assoc cut extra (@thin) bound coverage smallArity smallSlots
local notation "Operation" => operation arity cell shape assoc cut extra (@thin) bound coverage
local notation "Kind" => SignatureNativeReedyRoofAugmentedProfile.kind arity cell shape assoc cut extra bound coverage
local notation "Edge" => shape.arrow cone.anchor.2
local notation "Anchor" => shape.sort cone.anchor.1

private def augmentAt (state : Case Raw assoc bound cut i) :
    FamilyMap ((Now i).over.thenMap (index arity cell (shape.sort i)))
      (SignatureNativeReedyScopedRoofOperations.parameter arity cell shape assoc cut extra bound i state)
      (Map.identityMap _) :=
  ⟨SignatureNativeReedyAugmentedProfile.augment Raw assoc bound cut i state, fun point =>
    congrArg (fun map : Map (Now i).total (Profile arity cell (shape.sort i)) =>
      (index arity cell (shape.sort i)).apply (map.apply point)) (augment_forget Raw assoc bound cut i state)⟩

private theorem augmentAt_preserves (state : Case Raw assoc bound cut i) (same : Kind i = state) :
    (augmentAt arity cell shape assoc cut extra bound state).Preserves (Operation i)
      (SignatureNativeReedyScopedRoofOperations.parameterKan arity cell shape assoc cut extra bound i state) := by
  subst state
  exact SignatureNativeScopedReedyRoofComposition.projects arity cell shape assoc cut extra (@thin) bound coverage i

/-- The raw projection of the completed scope to the original retained anchor. -/
abbrev anchorFamily := (augmentAt arity cell shape assoc cut extra bound (.anchored cone)).thenFamily
  ((SignatureNativeReedyOriginalAnchorChart.family arity cell shape assoc cut extra bound cone).thenFamily
    (SignatureNativeRoofProfileBaseChange.toAnchor arity cell Edge))

private theorem anchorFamily_preserves (same : Kind i = .anchored cone) :
    (anchorFamily arity cell shape assoc cut extra bound cone).Preserves (Operation i) (Anchor).apex.family.kan :=
  FamilyMap.Preserves.thenFamily (augmentAt_preserves arity cell shape assoc cut extra (@thin) bound coverage (.anchored cone) same)
    (FamilyMap.Preserves.thenFamily
      (SignatureNativeReedyScopedAnchorKan.anchored_preserves arity cell shape assoc cut extra bound cone)
      (SignatureNativeRoofProfileBaseChange.preserves arity cell Edge))

private def keptMoveOf {i j : shape.Node} (edge : shape.Edge i j) (hit : shape.rank j < cut)
    {row : Entry shape (carriers arity cell X Y) (profiles arity cell X Y) (requests arity cell X Y) j}
    (same : row = (start arity cell shape cut).entry j hit)
    (raw : Move arity cell (shape.arrow edge) (Now i).over row.over (Now i).unit row.unit) :
    Move arity cell (shape.arrow edge) (Now i).over (request arity cell (shape.sort j)) (Now i).unit (Map.identityMap _) := by
  subst row
  exact raw

private theorem keptMoveOf_reads {i j : shape.Node} (edge : shape.Edge i j) (hit : shape.rank j < cut)
    {row : Entry shape (carriers arity cell X Y) (profiles arity cell X Y) (requests arity cell X Y) j}
    (same : row = (start arity cell shape cut).entry j hit)
    (raw : Move arity cell (shape.arrow edge) (Now i).over row.over (Now i).unit row.unit) :
    HEq (keptMoveOf arity cell shape cut extra bound edge hit same raw).value raw.value := by
  subst row
  rfl

private abbrev row_read := SignatureNativeReedyBoundaryCompletion.boundary_entry freeRelative
  (start arity cell shape cut) extra cone.anchor.1 cone.present

private abbrev originalMove := prefixMove arity cell Raw cone.anchor.2 (bound i) (bound cone.anchor.1)

private abbrev retainedMove := keptMoveOf arity cell shape cut extra bound cone.anchor.2 cone.present
  (row_read arity cell shape assoc cut extra bound cone) (originalMove arity cell shape assoc cut extra bound cone)

private theorem post_heq {Z E F F' : Context.{u}} (domain : Map Z E) {first : Map E F} {next : Map E F'}
    (same : F = F') (values : HEq first next) : HEq (domain.thenMap first) (domain.thenMap next) := by
  cases same
  cases values
  rfl

/-- The chosen anchored projection is the raw edge to the original retained row. -/
theorem anchorFamily_raw :
    HEq (anchorFamily arity cell shape assoc cut extra bound cone).value
      (originalMove arity cell shape assoc cut extra bound cone).value := by
  have rowType : (Now cone.anchor.1).total = (Anchor).apex.total :=
    congrArg Entry.total (row_read arity cell shape assoc cut extra bound cone)
  have boundaryRead : HEq (anchorFamily arity cell shape assoc cut extra bound cone).value
      ((SignatureNativeReedyAugmentedProfile.augment Raw assoc bound cut i (.anchored cone)).thenMap
        (anchorCoordinate Raw assoc bound cut cone)) :=
    post_heq (SignatureNativeReedyAugmentedProfile.augment Raw assoc bound cut i (.anchored cone)) rowType.symm
      (SignatureNativeReedyOriginalAnchorChart.chart_anchor arity cell shape assoc cut extra bound cone)
  have agreement : (SignatureNativeReedyAugmentedProfile.augment Raw assoc bound cut i (.anchored cone)).thenMap
      (anchorCoordinate Raw assoc bound cut cone) = (originalMove arity cell shape assoc cut extra bound cone).value := by
    rw [← anchor_self Raw assoc bound cut cone]
    exact augment_read Raw assoc bound cut (.anchored cone) cone.anchor.2 cone.present
  exact boundaryRead.trans (heq_of_eq agreement)

private theorem anchorFamily_reads :
    rawFamily arity cell Edge (retainedMove arity cell shape assoc cut extra bound cone) =
      anchorFamily arity cell shape assoc cut extra bound cone := by
  have exactRead := (keptMoveOf_reads arity cell shape cut extra bound cone.anchor.2 cone.present
    (row_read arity cell shape assoc cut extra bound cone) (originalMove arity cell shape assoc cut extra bound cone)).trans
      (anchorFamily_raw arity cell shape assoc cut extra bound cone).symm
  exact FamilyMap.equal_of_value_eq fun point => congrArg (fun map => map.apply point) (eq_of_heq exactRead)

/-- The completed scope refines the original retained anchor. Both exterior
    triangles and the displayed constructor name are the original ones. -/
abbrev refinement : (category arity cell X Y).Hom (Roof i) Anchor :=
  SignatureNativeRelativeRoofRenderingMaps.map arity cell (Render i)
    (SignatureNativeRelativeRoofRendering.original arity cell Anchor) Edge
    (retainedMove arity cell shape assoc cut extra bound cone)

/-- Decode the completed display and read its actual raw anchor projection. -/
theorem refinement_value :
    (refinement arity cell shape assoc cut extra (@thin) bound coverage smallArity smallSlots cone).value.value =
      (Render i).chart.decode.value.thenMap (anchorFamily arity cell shape assoc cut extra bound cone).value := by
  change (Render i).chart.decode.value.thenMap
      ((rawFamily arity cell Edge (retainedMove arity cell shape assoc cut extra bound cone)).value.thenMap (Map.identityMap _)) = _
  rw [anchorFamily_reads]
  rfl

/-- The same decoded arrow reads the original edge of the completed raw diagram. -/
theorem refinement_raw :
    HEq (refinement arity cell shape assoc cut extra (@thin) bound coverage smallArity smallSlots cone).value.value
      ((Render i).chart.decode.value.thenMap ((Raw).move cone.anchor.2 (bound i) (bound cone.anchor.1))) := by
  have rowType : (Now cone.anchor.1).total = (Anchor).apex.total :=
    congrArg Entry.total (row_read arity cell shape assoc cut extra bound cone)
  exact (heq_of_eq (refinement_value arity cell shape assoc cut extra (@thin) bound coverage smallArity smallSlots cone)).trans
    (post_heq (Render i).chart.decode.value rowType.symm (anchorFamily_raw arity cell shape assoc cut extra bound cone))

/-- Coverage by a retained anchor determines the actual augmented state. -/
theorem kind_of_coverage (interior : cut ≤ shape.rank i) (covered : coverage i interior = .anchored cone) :
    Kind i = .anchored cone := by
  unfold SignatureNativeReedyRoofAugmentedProfile.kind
  rw [dite_eq_right (Nat.not_lt_of_ge interior), covered]

/-- The anchoring refinement preserves the completed scoped operation. -/
theorem refinement_preserves (same : Kind i = .anchored cone) :
    (refinement arity cell shape assoc cut extra (@thin) bound coverage smallArity smallSlots cone).value.display.value.Preserves
      (Roof i).apex.family.kan (Anchor).apex.family.kan := by
  apply SignatureNativeRelativeRoofRenderingMaps.map_preserves
  rw [anchorFamily_reads]
  exact anchorFamily_preserves arity cell shape assoc cut extra (@thin) bound coverage cone same

end Refine

open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeTorusRecordedModels (Globular)
open SignatureNativeCheckedTorusFifthStrict.Native (diagram)
open SignatureNativeCheckedTorusRecordedArrows (RecordedModel)
open SignatureNativeCheckedTorusRecordedGuard (horns seedIn)
open SignatureNativeCheckedTorusHornReplacement (atQ)
open SignatureNativeCheckedTorusSelectedName (ChecksJ)
open SignatureNativeTorusRoofLexicalProfile (Roofs geometric lexical profile originalName)

attribute [local irreducible] SignatureNativeCheckedTorusFifthModels.checkedReader
attribute [local irreducible] SignatureNativeCheckedTorusFifthStrict.Native.diagram
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {K : Context.{u}} {P : Prefix K} {scope : Scope.{u}} (site : Site P.paths scope)
  (host : Host.{u}) (converts : Reflexive host)
  (X Y : RecordedModel (@diagram K P scope site host (@converts)))
  (input : BrownDiagramMatching.Shape (Roofs site (geometric site host converts X) (geometric site host converts Y)))
  (assoc : Assoc input) (cut extra : Nat)
  (thin : ∀ {j k : input.Node}, Subsingleton (input.Edge j k))
  (bound : ∀ i, input.rank i < cut+extra)
  (coverage : ∀ i, cut ≤ input.rank i → BoundaryCase site.input Globular.{u} input assoc cut extra i (bound i))
  (smallArity : ∀ old : P.models.Obj, Small.{u} (site.input.space old))
  (smallSlots : ∀ j, SmallAt.{u} (Σ k, input.Edge j k))
  {i : input.Node} (cone : Cone (predecessorShape (complete site.input Globular.{u} input cut extra) assoc (Nat.le_of_lt (bound i))) cut)

local notation "Completed" => roof site.input Globular input assoc cut extra (@thin) bound coverage smallArity smallSlots i
local notation "Lex" => lexical site host converts (geometric site host converts X) (geometric site host converts Y)
local notation "Exterior" => profile site host converts (geometric site host converts X) (geometric site host converts Y)

/-- An anchored completed scoped roof has the exact exterior J seed whenever
    the retained anchor passes its original checks. -/
theorem seed
    (same : SignatureNativeReedyRoofAugmentedProfile.kind site.input Globular.{u} input assoc cut extra bound coverage i =
      .anchored cone)
    (checks : ChecksJ site host converts (input.sort cone.anchor.1).apex) :
    (atQ ((Lex).object Completed) seedIn).thenMap
      ((originalName site host converts X Y Completed).map.value.thenMap ((Exterior).component Completed)) =
    (horns ((Lex).object Completed)).thenMap ((Exterior).component Completed) :=
  SignatureNativeTorusAnchoredSeed.seed site host converts X Y
    (refinement site.input Globular.{u} input assoc cut extra (@thin) bound coverage smallArity smallSlots cone)
    (refinement_preserves site.input Globular.{u} input assoc cut extra (@thin) bound coverage smallArity smallSlots cone same)
    checks

end
end NatCubical.Glue.Sections.SignatureNativeTorusScopedAnchoredSeed
