import CubicalSignatureNativeTorusScopedReedyProfileSelection
import CubicalSignatureNativeRelativeProfileMotionReadback
import CubicalSignatureNativeScopedReedyStationaryDiagram
import CubicalSignatureNativeReedyAugmentedMotion
import CubicalSignatureNativeRelativeRoofRawName

namespace NatCubical.Glue.Sections.SignatureNativeTorusScopedReedyArityLines

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeTorusRecordedModels (Globular)
open SignatureNativeCheckedTorusFifthStrict.Native (diagram)
open SignatureNativeCheckedTorusRecordedArrows (RecordedModel)
open SignatureNativeCheckedTorusSelectedName (ChecksJ)
open SignatureNativeTorusRoofLexicalProfile (Roofs geometric)
open SignatureNativeReedyRoofBoundaryKan (complete)
open SignatureNativeRelativeReedyRoofRendering (BoundaryCase)
open SignatureNativeScopedReedyRoofRendering (entry atNode)
open SignatureNativeScopedReedyRoofDiagram (rawMove)
open SignatureNativeTorusScopedReedyProfileSelection (FillingCompatible ExteriorSeed normalized fixed_line)
open SignatureNativeRelativeProfileMotionReadback (rawName physical physical_natural constant_at)
open SignatureNativeReedyRoofAugmentedProfile (augment kind)
open SignatureNativeReedyAugmentedMotion (promote promote_line promote_end)
open SignatureNativeRelativeRoofRenaming (rawOriginal)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeTorusMotionCharts (swap)
open SignatureNativePrefixRelativeMapSpaces (Product tensor)
open SignatureNativeRelativeReedyStationaryDiagram (Lines)
open SignatureNativeRelativeKanSmallness (Small SmallAt)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownOutgoingMatchingKan (Assoc)

universe u

noncomputable section

variable {K : Context.{u}} {P : Prefix K} {scope : Scope.{u}} (site : Site P.paths scope)
  (host : Host.{u}) (converts : Reflexive host)

attribute [local irreducible] SignatureNativeCheckedTorusFifthModels.checkedReader
attribute [local irreducible] SignatureNativeCheckedTorusFifthStrict.Native.diagram
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

private abbrev D := @diagram K P scope site host (@converts)

variable (X Y : RecordedModel (D site host converts))
  (input : BrownDiagramMatching.Shape (Roofs site (geometric site host converts X) (geometric site host converts Y)))
  (assoc : Assoc input) (cut extra : Nat)
  (thin : ∀ {i j : input.Node}, Subsingleton (input.Edge i j))
  (bound : ∀ i, input.rank i < cut+extra)
  (coverage : ∀ i, cut ≤ input.rank i → BoundaryCase site.input Globular.{u} input assoc cut extra i (bound i))
  (smallArity : ∀ old : P.models.Obj, Small.{u} (site.input.space old))
  (smallSlots : ∀ j, SmallAt.{u} (Σ k, input.Edge j k))
  (checks : ∀ i, input.rank i < cut → ChecksJ site host converts (input.sort i).apex)
  (keeps : ∀ {i j} (edge : input.Edge i j),
    FillingCompatible site host converts X Y input assoc cut extra (@thin) bound coverage smallArity smallSlots edge)
  (seeds : ∀ i, cut ≤ input.rank i →
    ExteriorSeed site host converts X Y input assoc cut extra (@thin) bound coverage smallArity smallSlots i)

local notation "NodeEntry" => entry site.input Globular input cut extra bound
local notation "Raw" => complete site.input Globular input cut extra
local notation "Render" => atNode site.input Globular input assoc cut extra (@thin) bound coverage smallArity smallSlots
local notation "Norm" => normalized site host converts X Y input assoc cut extra (@thin)
  bound coverage smallArity smallSlots checks (@keeps) seeds
local notation "Kind" => kind site.input Globular input assoc cut extra bound coverage
local notation "Augment" => augment site.input Globular input assoc cut extra bound coverage

abbrev name (i : input.Node) := rawName site (R := input.sort i) (NodeEntry i).unit

private abbrev row (i : input.Node) := (Norm).rows.row i (bound i)
private abbrev fixedProfile (i : input.Node) := (Norm).fixesProfile i (bound i)

local notation "Name" => name site host converts X Y input cut extra bound
local notation "Row" => row site host converts X Y input assoc cut extra (@thin)
  bound coverage smallArity smallSlots checks (@keeps) seeds
local notation "Fixed" => fixedProfile site host converts X Y input assoc cut extra (@thin)
  bound coverage smallArity smallSlots checks (@keeps) seeds

def overProfile (i : input.Node) :
    RelativeMapHomotopy ((Name i).thenMap (NodeEntry i).over) (NodeEntry i).over :=
  physical site host converts (Render i) (Row i).line (Fixed i)

local notation "RawLine" => overProfile site host converts X Y input assoc cut extra (@thin)
  bound coverage smallArity smallSlots checks (@keeps) seeds

theorem profile_start (i : input.Node) : ((RawLine i).atEnd false).value = Name i :=
  SignatureNativeRelativeProfileMotionReadback.starts site host converts (Render i) (Row i).line (Fixed i) (Row i).starts

private abbrev changeName {i j : input.Node} (edge : input.Edge i j) :=
  tensor (Map.identityMap Globular.{u}) (site.input.change (input.arrow edge).value.old)

theorem profile_natural {i j : input.Node} (edge : input.Edge i j)
    {d : Nat} (point : (Product Globular.{u} (site.input.space (input.sort i).apex.old)).At d) :
    ((Raw).move edge (bound i) (bound j)).apply ((RawLine i).line point) =
      (RawLine j).line ((changeName site host converts X Y input edge).apply point) :=
  physical_natural site host converts (Render i) (Row i).line (Fixed i)
    (Render j) (input.arrow edge) (rawMove site.input Globular.{u} input cut extra bound edge)
    (Row j).line (Fixed j) ((Norm).rows.natural edge (bound i)) point

theorem profile_kept (i : input.Node) (hit : input.rank i < cut)
    {d : Nat} (point : (Product Globular.{u} (site.input.space (input.sort i).apex.old)).At d) :
    (RawLine i).line point = (NodeEntry i).total.restrict ((Name i).apply point) CubeSub.weaken :=
  constant_at site host converts (Render i) (Row i).line (Fixed i)
    (fixed_line site host converts X Y input assoc cut extra (@thin)
      bound coverage smallArity smallSlots checks (@keeps) seeds i hit) point

private theorem seed_natural {i j : input.Node} (edge : input.Edge i j) :
    (Name i).thenMap ((Raw).move edge (bound i) (bound j)) =
      (changeName site host converts X Y input edge).thenMap (Name j) :=
  SignatureNativeRelativeRoofRawName.natural site.input Globular.{u} (NodeEntry i).unit (NodeEntry j).unit
    (input.arrow edge) (rawMove site.input Globular.{u} input cut extra bound edge)

private theorem held {i j : input.Node} (edge : input.Edge i j) (hit : input.rank j < cut)
    {d : Nat} (point : (Product Globular.{u} (site.input.space (input.sort i).apex.old)).At d) :
    ((Raw).move edge (bound i) (bound j)).apply ((RawLine i).line point) =
      (NodeEntry j).total.restrict (((Raw).move edge (bound i) (bound j)).apply ((Name i).apply point)) CubeSub.weaken :=
  (profile_natural site host converts X Y input assoc cut extra (@thin)
    bound coverage smallArity smallSlots checks (@keeps) seeds edge point).trans
    ((profile_kept site host converts X Y input assoc cut extra (@thin)
      bound coverage smallArity smallSlots checks (@keeps) seeds j hit _).trans
      (congrArg (fun value => (NodeEntry j).total.restrict value CubeSub.weaken)
        (congrArg (fun map => map.apply point) (seed_natural site host converts X Y input cut extra bound edge)).symm))

private def promoted (i : input.Node) :
    RelativeMapHomotopy ((Name i).thenMap (Augment i).value) (Augment i).value :=
  promote Raw assoc bound cut (Name i) (RawLine i)
    (fun hit {_} point => profile_kept site host converts X Y input assoc cut extra (@thin)
      bound coverage smallArity smallSlots checks (@keeps) seeds i hit point)
    (fun {_} edge hit {_} point => held site host converts X Y input assoc cut extra (@thin)
      bound coverage smallArity smallSlots checks (@keeps) seeds edge hit point) (Kind i)

local notation "Promoted" => promoted site host converts X Y input assoc cut extra (@thin)
  bound coverage smallArity smallSlots checks (@keeps) seeds

private theorem promoted_reads (i : input.Node) {d : Nat}
    (point : (Product Globular.{u} (site.input.space (input.sort i).apex.old)).At d) :
    (Promoted i).line point = (RawLine i).line point :=
  promote_line Raw assoc bound cut (Name i) (RawLine i) _ _ (Kind i) point

theorem promoted_ends (i : input.Node) (side : Bool) :
    ((Promoted i).atEnd side).value = ((RawLine i).atEnd side).value :=
  promote_end Raw assoc bound cut (Name i) (RawLine i) _ _ (Kind i) side

private abbrev toCellFirst (i : input.Node) :
    Map ((attachment site.input Globular.{u}).total (input.sort i).apex.old)
      (Product Globular.{u} (site.input.space (input.sort i).apex.old)) := swap

private abbrev arityName (i : input.Node) := rawOriginal site.input Globular.{u} (R := input.sort i) (NodeEntry i).unit

def arityLine (i : input.Node) :
    RelativeMapHomotopy
      ((arityName site host converts X Y input cut extra bound i).thenMap (Augment i).value) (Augment i).value :=
  (Promoted i).precompose (toCellFirst site host converts X Y input i)

local notation "ArityLine" => arityLine site host converts X Y input assoc cut extra (@thin)
  bound coverage smallArity smallSlots checks (@keeps) seeds

theorem arity_start (i : input.Node) :
    ((ArityLine i).atEnd false).value = arityName site host converts X Y input cut extra bound i :=
  congrArg (toCellFirst site host converts X Y input i).thenMap
    ((promoted_ends site host converts X Y input assoc cut extra (@thin)
      bound coverage smallArity smallSlots checks (@keeps) seeds i false).trans
      (profile_start site host converts X Y input assoc cut extra (@thin)
        bound coverage smallArity smallSlots checks (@keeps) seeds i))

theorem arity_natural {i j : input.Node} (edge : input.Edge i j) {d : Nat}
    (point : ((attachment site.input Globular.{u}).total (input.sort i).apex.old).At d) :
    ((Raw).move edge (bound i) (bound j)).apply ((ArityLine i).line point) =
      (ArityLine j).line (((attachment site.input Globular.{u}).map (input.arrow edge).value.old).value.apply point) :=
  let reads := promoted_reads site host converts X Y input assoc cut extra (@thin)
    bound coverage smallArity smallSlots checks (@keeps) seeds
  (congrArg ((Raw).move edge (bound i) (bound j)).apply (reads i point.swap)).trans
    ((profile_natural site host converts X Y input assoc cut extra (@thin)
      bound coverage smallArity smallSlots checks (@keeps) seeds edge point.swap).trans (reads j _).symm)

/-- The rank-table trajectories become the actual strict name lines in
    the arity-first attachment. Their full augmented profiles are held fixed. -/
def lines : Lines site.input Globular.{u} input assoc cut extra bound coverage where
  line := ArityLine
  starts := arity_start site host converts X Y input assoc cut extra (@thin)
    bound coverage smallArity smallSlots checks (@keeps) seeds
  natural {_ _} edge {_} point := arity_natural site host converts X Y input assoc cut extra (@thin)
    bound coverage smallArity smallSlots checks (@keeps) seeds edge point

end
end NatCubical.Glue.Sections.SignatureNativeTorusScopedReedyArityLines
