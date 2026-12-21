import CubicalSignatureNativeTorusRelativeAugmentedMotion
import CubicalSignatureNativeRelativeRoofRenaming
import CubicalSignatureNativeTorusMotionCharts

namespace NatCubical.Glue.Sections.SignatureNativeTorusRelativeArityLines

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
open SignatureNativeRelativeReedyRoofRendering (BoundaryCase entry)
open SignatureNativeReedyRoofAugmentedProfile (augment Q)
open SignatureNativeRelativeRoofRenaming (rawOriginal)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeTorusMotionCharts (swap)
open SignatureNativePrefixRelativeMapSpaces (Product tensor)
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
set_option maxHeartbeats 1200000

private abbrev D := @diagram K P scope site host (@converts)

variable (X Y : RecordedModel (D site host converts))
  (input : BrownDiagramMatching.Shape (Roofs site (geometric site host converts X) (geometric site host converts Y)))
  (assoc : Assoc input) (cut extra : Nat)
  (boundaryLeft : ∀ j, input.rank j < cut →
    (input.sort j).left.display.value.Preserves (input.sort j).apex.family.kan (geometric site host converts X).family.kan)
  (boundaryRight : ∀ j, input.rank j < cut →
    (input.sort j).right.display.value.Preserves (input.sort j).apex.family.kan (geometric site host converts Y).family.kan)
  (boundaryEdges : ∀ {j k : input.Node} (edge : input.Edge j k), input.rank j < cut →
    (input.arrow edge).value.display.value.Preserves (input.sort j).apex.family.kan (input.sort k).apex.family.kan)
  (smallArity : ∀ old : P.models.Obj, Small.{u} (site.input.space old))
  (smallSlots : ∀ j, SmallAt.{u} (Σ k, input.Edge j k))
  (bound : ∀ i, input.rank i < cut+extra)
  (coverage : ∀ i, cut ≤ input.rank i → BoundaryCase site.input Globular.{u} input assoc cut extra i (bound i))
  (checks : ∀ i, input.rank i < cut → ChecksJ site host converts (input.sort i).apex)

local notation "NodeEntry" => entry site.input Globular input cut extra bound
local notation "Raw" => complete site.input Globular input cut extra
local notation "Augment" => augment site.input Globular input assoc cut extra bound coverage
local notation "CellFirst" => SignatureNativeTorusRelativeAugmentedMotion.line site host converts X Y input assoc cut extra
  boundaryLeft boundaryRight (@boundaryEdges) smallArity smallSlots bound coverage checks

/-- The original raw name on the arity-first domain of the attachment. -/
abbrev source (i : input.Node) := rawOriginal site.input Globular.{u} (NodeEntry i).unit

private abbrev switch (i : input.Node) : Map ((attachment site.input Globular.{u}).total (input.sort i).apex.old)
    (Product Globular.{u} (site.input.space (input.sort i).apex.old)) := swap

private theorem source_reads (i : input.Node) : (switch site host converts X Y input i).thenMap
    (SignatureNativeTorusRelativeReedyMotionReadback.name site host converts X Y input cut extra bound i) =
    source site host converts X Y input cut extra bound i := rfl

/-- Read the actual augmented motion with its arity first, as prescribed
    by the original attachment. -/
def line (i : input.Node) : RelativeMapHomotopy
    ((source site host converts X Y input cut extra bound i).thenMap (Augment i).value) (Augment i).value :=
  (CellFirst i).precompose (switch site host converts X Y input i)

local notation "ArityFirst" => line site host converts X Y input assoc cut extra boundaryLeft boundaryRight (@boundaryEdges)
  smallArity smallSlots bound coverage checks

/-- Both endpoints use exactly the same swap as the whole line. -/
theorem endpoints (i : input.Node) (side : Bool) : ((ArityFirst i).atEnd side).value =
    (switch site host converts X Y input i).thenMap ((CellFirst i).atEnd side).value := rfl

/-- The first endpoint is the complete original raw attachment name. -/
theorem starts (i : input.Node) :
    ((ArityFirst i).atEnd false).value = source site host converts X Y input cut extra bound i :=
  (endpoints site host converts X Y input assoc cut extra boundaryLeft boundaryRight (@boundaryEdges)
    smallArity smallSlots bound coverage checks i false).trans
      ((congrArg (switch site host converts X Y input i).thenMap
        (SignatureNativeTorusRelativeAugmentedMotion.starts site host converts X Y input assoc cut extra
          boundaryLeft boundaryRight (@boundaryEdges) smallArity smallSlots bound coverage checks i)).trans
        (source_reads site host converts X Y input cut extra bound i))

/-- The arity-first whole lines use the original strict attachment
    substitution on every proper refinement. -/
theorem natural {i j : input.Node} (edge : input.Edge i j) {d : Nat}
    (point : ((attachment site.input Globular.{u}).total (input.sort i).apex.old).At d) :
    ((Raw).move edge (bound i) (bound j)).apply ((ArityFirst i).line point) =
      (ArityFirst j).line (((attachment site.input Globular.{u}).map (input.arrow edge).value.old).value.apply point) :=
  SignatureNativeTorusRelativeAugmentedMotion.natural site host converts X Y input assoc cut extra
    boundaryLeft boundaryRight (@boundaryEdges) smallArity smallSlots bound coverage checks edge point.swap

/-- At a kept vertex the line is literally stationary in the original
    entire raw carrier on its arity-first domain. -/
theorem kept_constant (i : input.Node) (hit : input.rank i < cut) {d : Nat}
    (point : ((attachment site.input Globular.{u}).total (input.sort i).apex.old).At d) :
    (ArityFirst i).line point = (NodeEntry i).total.restrict
      ((source site host converts X Y input cut extra bound i).apply point) CubeSub.weaken :=
  SignatureNativeTorusRelativeAugmentedMotion.kept_constant site host converts X Y input assoc cut extra
    boundaryLeft boundaryRight (@boundaryEdges) smallArity smallSlots bound coverage checks i hit point.swap

private theorem stationary_heq {S E Q' : Context.{u}} (name : Map S E) (over : Map E Q')
    (motion : RelativeMapHomotopy (name.thenMap over) over) (context : Q' = E)
    (identity : HEq over (Map.identityMap E))
    (fixed : ∀ {d} (point : S.At d), motion.line point = E.restrict (name.apply point) CubeSub.weaken) :
    HEq motion (RelativeMapHomotopy.stationary (show FamilyMap (name.thenMap (Map.identityMap E))
      (Map.identityMap E) (Map.identityMap E) from ⟨name, fun _ => rfl⟩)) := by
  subst Q'
  cases eq_of_heq identity
  apply heq_of_eq
  rcases motion with ⟨flow, over, real⟩
  have same := funext fun d => funext fun point => @fixed d point
  change @flow = @fun _ point => E.restrict (name.apply point) CubeSub.weaken at same
  cases same
  rfl

/-- Reordering the domain retains the complete fixed boundary line as
    an actual stationary homotopy over the identity of the whole carrier. -/
theorem kept_whole (i : input.Node) (hit : input.rank i < cut) : HEq (ArityFirst i)
    (RelativeMapHomotopy.stationary (show FamilyMap
      ((source site host converts X Y input cut extra bound i).thenMap (Map.identityMap (NodeEntry i).total))
      (Map.identityMap (NodeEntry i).total) (Map.identityMap _) from
        ⟨source site host converts X Y input cut extra bound i, fun _ => rfl⟩)) :=
  stationary_heq (source site host converts X Y input cut extra bound i) (Augment i).value (ArityFirst i)
    (SignatureNativeReedyRoofAugmentedProfile.kept_space site.input Globular.{u} input assoc cut extra bound coverage i hit)
    (SignatureNativeReedyRoofAugmentedProfile.kept_map site.input Globular.{u} input assoc cut extra bound coverage i hit)
    (fun {_} point => kept_constant site host converts X Y input assoc cut extra boundaryLeft boundaryRight
      (@boundaryEdges) smallArity smallSlots bound coverage checks i hit point)

end
end NatCubical.Glue.Sections.SignatureNativeTorusRelativeArityLines
