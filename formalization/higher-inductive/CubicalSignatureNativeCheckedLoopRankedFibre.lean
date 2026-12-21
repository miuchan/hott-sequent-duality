import CubicalSignatureNativeCheckedLoopRoofInitiality
import CubicalSignatureNativeSmallAttachmentRoofAssembly

namespace NatCubical.Glue.Sections.SignatureNativeCheckedLoopRankedFibre

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeCheckedPointedLoop (AdmitsPoint)
open SignatureNativeRelativeKanSmallness (Small)
open SignatureNativeCheckedLoopDisplays (Models readAttachment underlying)
open SignatureNativeCheckedLoopAttachmentModels (attached read)
open SignatureNativeCheckedLoopKanCompletion (raw_small source source_reads unit)
open SignatureNativeCheckedLoopCoherentFree (targetFibre pulledAttachment restrictionMap)
open SignatureNativePrefixLoopAttachment (Loop)
open SignatureNativePrefixRelativeMapSpaces (Space parameterInclusion)
open SignatureNativeRelativeKanMappingUniform (nativeRestriction)
open SignatureNativeSmallAttachmentModels (Marked Arrow)
open SignatureNativeSmallAttachmentHypercovers (hypercovers)
open SignatureNativeSmallAttachmentCompletion (candidate raw)
open SignatureNativeSmallAttachmentCotensor (cotensorAlgebra)
open SignatureNativeSmallAttachmentRankedRoofs (substitution)
open SignatureNativeAttachmentMappingContraction
  (Maps RankedArrowOver fromRanked toRanked restrictRanked fromRanked_restrict toRanked_fromRanked fromRanked_toRanked)
open SignatureNativeSmallAttachmentRoofRealizationComparison (NerveEquivalence)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open CubicalMaps (Iso)
open RoofLocalization (Functor Transformation)
open RoofNerves
open SignatureRankedSectionedRoofNerve (evaluate evaluate_eq graphFunctor graphRefinement evaluate_graph evaluate_restrict)
open SignatureRankedSectionedRoofNerve (SectionedRoof)
open SignatureRankedArrowCalculus.Cotensor (Cube unit_then)
open SignatureRankedSectionedRoofNerve (category restrictFunctor)
open SignatureRankedSectionedRoofNerve (discrete)

universe u v

noncomputable section

set_option maxHeartbeats 900000

variable {B : Context.{u}} {P : Prefix B} {scope : Scope.{u}}
variable (site : Site P.paths scope) (host : Host.{u}) (accepted : AdmitsPoint site host)
variable (small : ∀ X : P.models.Obj, Small.{u} (site.input.space X))
variable {start : P.models.Obj} (target : Models site host accepted)
variable (earlier : P.models.Hom start (underlying site host accepted target).old)

abbrev sourceSize := raw_small site start (small start)
abbrev geometricTarget := read site host accepted target
abbrev geometricSource := candidate (attached := attached site) small (sourceSize site small (start := start))
abbrev mapping := Maps small (sourceSize site small (start := start)) (geometricTarget site host accepted target) earlier

private abbrev chart := targetFibre site host accepted
  (source := source site host accepted start (small start)) (target := target) earlier

abbrev ambient := Space (geometricSource site small (start := start)).project (chart site host accepted small target earlier).family.projection

/-- A fixed original point-and-loop name is constant only in the new
mapping-cube parameter. Its old arity and entire signed line are retained. -/
def prescribed (rank : Nat) : (Space ((attached site).project start) (chart site host accepted small target earlier).family.projection).At rank :=
  let wanted := pulledAttachment site host accepted
    (source := source site host accepted start (small start)) (target := target) earlier
  let indexed : wanted.value.thenMap (chart site host accepted small target earlier).family.projection = (attached site).project start :=
    Map.equal_of_apply_eq (fun point => wanted.over point)
  ⟨(SignatureAlgebraMapCubes.forget ((attached site).total start) rank).thenMap wanted.value,
    congrArg (SignatureAlgebraMapCubes.forget ((attached site).total start) rank).thenMap indexed⟩

private theorem restriction_reads {rank : Nat} (cube : (ambient site host accepted small target earlier).At rank) :
    (restrictionMap site host accepted (source := source site host accepted start (small start)) (target := target) earlier).apply cube =
      (nativeRestriction (raw (attached site) start).carrier
        ⟨_, (chart site host accepted small target earlier).family.projection⟩ (small start) (sourceSize site small)).apply cube := by
  apply Subtype.ext
  apply Map.equal_of_apply_eq
  intro d point
  have exactName :
      (Loop.read (readAttachment site host accepted (source site host accepted start (small start)))).name.value =
        (geometricSource site small (start := start)).name.value := by
    rw [source_reads]
    exact congrArg FamilyMap.value (Loop.name_read (unit site start (small start)))
  exact congrArg (fun name => cube.val.apply (name.apply point.1, point.2)) exactName

/-- In every rank, the actual relative attachment mapping cube has exactly
the fibre condition imposed by the written point and whole loop. -/
theorem mapping_iff {rank : Nat} (cube : (ambient site host accepted small target earlier).At rank) :
    (restrictionMap site host accepted (source := source site host accepted start (small start)) (target := target) earlier).apply cube =
      prescribed site host accepted small target earlier rank ↔
    ∃ read : (mapping site host accepted small target earlier).At rank, read.val = cube := by
  rw [restriction_reads]
  constructor
  · intro acceptedCube
    exact ⟨⟨cube, acceptedCube⟩, rfl⟩
  · rintro ⟨read, rfl⟩
    exact read.property

local notation "Circle" => attached site
local notation "Starting" => geometricSource site small (start := start)
local notation "Ending" => geometricTarget site host accepted target
local notation "Size" => sourceSize site small (start := start)
local notation "MapsAt" => mapping site host accepted small target earlier

private abbrev writtenRestrictions := restrictionMap site host accepted (source := source site host accepted start (small start))
  (target := target) earlier

/-- Keep the literal written restriction equation as a cubical subpresheaf,
with its original generalized probes. -/
def writtenFibre : Presheaf.{u+1} where
  At rank := {cube : (ambient site host accepted small target earlier).At rank //
    (writtenRestrictions site host accepted small target earlier).apply cube = prescribed site host accepted small target earlier rank}
  restrict cube sub := ⟨(ambient site host accepted small target earlier).restrict cube.val sub,
    ((writtenRestrictions site host accepted small target earlier).natural cube.val sub).symm.trans
      (congrArg (fun named => (Space ((attached site).project start)
        (chart site host accepted small target earlier).family.projection).restrict named sub) cube.property)⟩
  identity cube := Subtype.ext ((ambient site host accepted small target earlier).identity cube.val)
  compose cube first last := Subtype.ext ((ambient site host accepted small target earlier).compose cube.val first last)
  congruent cube _ _ reads := Subtype.ext ((ambient site host accepted small target earlier).congruent cube.val reads)

/-- The chosen completion and the written fibre have the same whole cubes
and the same substitutions. Both directions retain the actual map. -/
def fibreIso : Iso MapsAt (writtenFibre site host accepted small target earlier) where
  forward := ⟨fun cube => ⟨cube.val, (mapping_iff site host accepted small target earlier cube.val).mpr ⟨cube, rfl⟩⟩,
    fun _ _ => rfl⟩
  backward := ⟨fun cube => ⟨cube.val, ((restriction_reads site host accepted small target earlier cube.val).symm.trans cube.property)⟩,
    fun _ _ => rfl⟩
  backward_forward _ := rfl
  forward_backward _ := rfl

/-- The relative completion supplies a centre in every degree of the
literal written fibre. -/
def centre (rank : Nat) : (writtenFibre site host accepted small target earlier).At rank :=
  (fibreIso site host accepted small target earlier).forward.apply
    (SignatureNativeAttachmentMappingContraction.centre small Size Ending earlier rank)

/-- This whole path fixes the original earlier arrow and the point and
loop equations of the requested relative extension. -/
def contract {rank : Nat} (cube : (writtenFibre site host accepted small target earlier).At rank) :
    (writtenFibre site host accepted small target earlier).At (rank+1) :=
  let exactFibre := fibreIso site host accepted small target earlier
  exactFibre.forward.apply (SignatureNativeAttachmentMappingContraction.contract small Size Ending earlier
    (exactFibre.backward.apply cube))

theorem contract_lower {rank : Nat} (cube : (writtenFibre site host accepted small target earlier).At rank) :
    (writtenFibre site host accepted small target earlier).restrict (contract site host accepted small target earlier cube)
      (CubeSub.close false) = centre site host accepted small target earlier rank :=
  let exactFibre := fibreIso site host accepted small target earlier
  ((exactFibre.forward.natural _ _).symm).trans
    (congrArg exactFibre.forward.apply (SignatureNativeAttachmentMappingContraction.contract_lower small Size Ending earlier
      (exactFibre.backward.apply cube)))

theorem contract_upper {rank : Nat} (cube : (writtenFibre site host accepted small target earlier).At rank) :
    (writtenFibre site host accepted small target earlier).restrict (contract site host accepted small target earlier cube)
      (CubeSub.close true) = cube :=
  let exactFibre := fibreIso site host accepted small target earlier
  ((exactFibre.forward.natural _ _).symm).trans
    ((congrArg exactFibre.forward.apply (SignatureNativeAttachmentMappingContraction.contract_upper small Size Ending earlier
      (exactFibre.backward.apply cube))).trans (exactFibre.forward_backward cube))

theorem contract_natural {rank degree : Nat} (cube : (writtenFibre site host accepted small target earlier).At rank)
    (shape : CubeSub rank degree) :
    (writtenFibre site host accepted small target earlier).restrict (contract site host accepted small target earlier cube) shape.lift =
      contract site host accepted small target earlier ((writtenFibre site host accepted small target earlier).restrict cube shape) :=
  let exactFibre := fibreIso site host accepted small target earlier
  ((exactFibre.forward.natural _ _).symm).trans
    (congrArg exactFibre.forward.apply ((SignatureNativeAttachmentMappingContraction.contract_natural small Size Ending earlier
      (exactFibre.backward.apply cube) shape).trans
        (congrArg (SignatureNativeAttachmentMappingContraction.contract small Size Ending earlier)
          ((exactFibre.backward.natural cube shape).symm))))

private abbrev roofsAt (rank : Nat) := category (cotensorAlgebra Circle rank) (Marked Circle) Starting Ending

/-- Keep precisely the sectioned ranked roofs whose evaluated whole map
has the specified earlier arrow. Ordinary roof refinements act on the
full chosen section and therefore preserve this condition. -/
def heldRoofs (rank : Nat) : SortCategory.{u+1,u+1} where
  Obj := {roof : (roofsAt site host accepted small target rank).Obj // (evaluate roof).old = earlier}
  Hom first next := (roofsAt site host accepted small target rank).Hom first.val next.val
  id roof := (roofsAt site host accepted small target rank).id roof.val
  thenDo := (roofsAt site host accepted small target rank).thenDo
  id_then move := (roofsAt site host accepted small target rank).id_then move
  then_id move := (roofsAt site host accepted small target rank).then_id move
  assoc first next last := (roofsAt site host accepted small target rank).assoc first next last

variable (rank : Nat)

private abbrev graphAt := graphFunctor
  (T := cotensorAlgebra Circle rank) (weak := Marked Circle) (Y := Ending) ((hypercovers Circle).identities Starting)

/-- Evaluating the entire chosen section of a roof gives the cubical
extension at that exact earlier arrow. -/
def evaluation : Functor (heldRoofs site host accepted small target earlier rank) (discrete ((MapsAt).At rank)) where
  obj roof := fromRanked small Size Ending earlier ⟨evaluate roof.val, roof.property⟩
  map move := ⟨congrArg (fromRanked small Size Ending earlier) (Subtype.ext (evaluate_eq move))⟩
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

private def graphFromCube (cube : (MapsAt).At rank) : (heldRoofs site host accepted small target earlier rank).Obj :=
  let named := toRanked small Size Ending earlier cube
  ⟨(graphAt site host accepted small target rank).obj named.val,
    (congrArg Arrow.old (evaluate_graph (T := cotensorAlgebra Circle rank) (Y := Ending)
      ((hypercovers Circle).identities Starting) named.val)).trans named.property⟩

def graph : Functor (discrete ((MapsAt).At rank)) (heldRoofs site host accepted small target earlier rank) where
  obj := graphFromCube site host accepted small target earlier rank
  map same := (graphAt site host accepted small target rank).map
    ⟨congrArg (fun cube => (toRanked small Size Ending earlier cube).val) same.down⟩
  map_id _ := (graphAt site host accepted small target rank).map_id _
  map_comp _ _ := (graphAt site host accepted small target rank).map_comp _ _

private theorem evaluation_graph_reads (cube : (MapsAt).At rank) :
    (evaluation site host accepted small target earlier rank).obj ((graph site host accepted small target earlier rank).obj cube) = cube :=
  (congrArg (fromRanked small Size Ending earlier)
    (Subtype.ext (evaluate_graph (T := cotensorAlgebra Circle rank) (Y := Ending)
      ((hypercovers Circle).identities Starting) (toRanked small Size Ending earlier cube).val))).trans
    (fromRanked_toRanked small Size Ending earlier cube)

private theorem equalityOfDiscreteFunctors {D : SortCategory} {α : Type v}
    {F G : Functor D (discrete α)} (objects : F.obj = G.obj) : F = G := by
  cases F with
  | mk source first _ _ =>
    cases G with
    | mk next later _ _ =>
      cases objects
      have exact : @first = @later := by
        funext a b move
        exact Subsingleton.elim _ _
      cases exact
      rfl

private theorem graph_evaluate_eq
    (roof : (heldRoofs site host accepted small target earlier rank).Obj) :
    (toRanked small Size Ending earlier ((evaluation site host accepted small target earlier rank).obj roof)).val = evaluate roof.val :=
  congrArg Subtype.val (toRanked_fromRanked small Size Ending earlier ⟨evaluate roof.val, roof.property⟩)

private theorem graphRefinementUnique {cube : (MapsAt).At rank} {roof : (heldRoofs site host accepted small target earlier rank).Obj}
    (one two : (heldRoofs site host accepted small target earlier rank).Hom
      ((graph site host accepted small target earlier rank).obj cube) roof) : one = two :=
  SignatureRankedSectionedRoofNerve.Refinement.ext ((unit_then _ one.underlying.value).symm.trans
    (one.keeps.trans (two.keeps.symm.trans (unit_then _ two.underlying.value))))

private def reduction : Transformation
    ((evaluation site host accepted small target earlier rank).comp (graph site host accepted small target earlier rank))
    (Nerve.identity (heldRoofs site host accepted small target earlier rank)) where
  component roof := graphRefinement ((hypercovers Circle).identities Starting) _ roof.val
    (graph_evaluate_eq site host accepted small target earlier rank roof).symm
  natural _ := graphRefinementUnique site host accepted small target earlier rank _ _

/-- At every exterior rank a sectioned roof with fixed earlier component
is equivalent, on its full nerve, to the discrete set of exact relative
extension cubes. The inverse is the actual graph of the same cube. -/
def evaluationEquivalence : NerveEquivalence (evaluation site host accepted small target earlier rank) := by
  let make := graph site host accepted small target earlier rank
  let read := evaluation site host accepted small target earlier rank
  have reads : make.comp read = Nerve.identity (discrete ((MapsAt).At rank)) :=
    equalityOfDiscreteFunctors (F := make.comp read) (G := Nerve.identity _)
      (funext (evaluation_graph_reads site host accepted small target earlier rank))
  exact ⟨make,
    .step (Nerve.transformationHomotopy (reduction site host accepted small target earlier rank)),
    reads.symm ▸ .refl _⟩

variable {degree : Nat} (shape : CubeSub rank degree)

private abbrev unrestricted := restrictFunctor (Marked Circle) (substitution Circle shape) Starting Ending

/-- All ordinal chains act through this functor, and every exterior cube
substitution keeps the same specified earlier model arrow. -/
def restrict : Functor (heldRoofs site host accepted small target earlier rank) (heldRoofs site host accepted small target earlier degree) where
  obj roof :=
    let expected := restrictRanked small Size Ending earlier ⟨evaluate roof.val, roof.property⟩ shape
    ⟨(unrestricted site host accepted small target rank shape).obj roof.val,
      (congrArg Arrow.old (evaluate_restrict (substitution Circle shape) roof.val)).trans expected.property⟩
  map move := (unrestricted site host accepted small target rank shape).map move
  map_id roof := (unrestricted site host accepted small target rank shape).map_id roof.val
  map_comp first last := (unrestricted site host accepted small target rank shape).map_comp first last

theorem evaluation_restrict (roof : (heldRoofs site host accepted small target earlier rank).Obj) :
    (evaluation site host accepted small target earlier degree).obj
      ((restrict site host accepted small target earlier rank shape).obj roof) =
    (MapsAt).restrict ((evaluation site host accepted small target earlier rank).obj roof) shape :=
  (congrArg (fromRanked small Size Ending earlier)
    (Subtype.ext (evaluate_restrict (substitution Circle shape) roof.val))).trans
    (fromRanked_restrict small Size Ending earlier ⟨evaluate roof.val, roof.property⟩ shape)

end
end NatCubical.Glue.Sections.SignatureNativeCheckedLoopRankedFibre
