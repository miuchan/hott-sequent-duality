import CubicalSignatureNativeScopedReedyStationaryDiagram
import CubicalSignatureSubdivisionBoundaryCatalogue
import CubicalSignatureInverseFlagFunctors
import CubicalSignatureNativeRoofDiagramLifting

namespace NatCubical.Glue.Sections.SignatureNativeScopedReedyFlagComparison

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativeSmallAttachmentModels (Model)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeRoofExteriorProfiles (category)
open SignatureNativeRelativeReedyRoofRendering (BoundaryCase)
open SignatureNativeRelativeReedyStationaryDiagram (Lines)
open SignatureSubdivisionBoundaryAnchor (Flag OnBoundary inverseShape)
open SignatureNativeRelativeKanSmallness (Small SmallAt)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Transformation)
open GuardedHomotopyZigzags (SimplicialZigzag)
open RoofNerves

universe u

noncomputable section

variable {K : Context.{u}} {P : Prefix K} (arity : Shape P.paths) (cell : Context.{u})
  {X Y : Model (attachment arity cell)} {V : Type (u+1)} (precedes : V → V → Prop) (boundary : V → Bool)
  (input : Functor (SignatureSubdivisionBoundaryAnchor.category precedes) (category arity cell X Y))
  (cut : Nat) (boundaryBound : ∀ i : Flag precedes, OnBoundary boundary i → i.vertices.length < cut)

private abbrev catalogue := SignatureSubdivisionBoundaryCatalogue.shape arity cell precedes boundary input cut boundaryBound
private abbrev laws : BrownOutgoingMatchingKan.Assoc (catalogue arity cell precedes boundary input cut boundaryBound) :=
  SignatureSubdivisionBoundaryCatalogue.assoc arity cell precedes boundary input cut boundaryBound

variable (extra : Nat)
  (bound : ∀ i, (catalogue arity cell precedes boundary input cut boundaryBound).rank i < cut+extra)
  (coverage : ∀ i, cut ≤ (catalogue arity cell precedes boundary input cut boundaryBound).rank i →
    BoundaryCase arity cell (catalogue arity cell precedes boundary input cut boundaryBound)
      (laws arity cell precedes boundary input cut boundaryBound) cut extra i (bound i))
  (smallArity : ∀ old : P.models.Obj, Small.{u} (arity.space old))
  (smallSlots : ∀ j, SmallAt.{u} (Σ k, (inverseShape precedes).Edge j k))
  (lines : Lines arity cell (catalogue arity cell precedes boundary input cut boundaryBound)
    (laws arity cell precedes boundary input cut boundaryBound) cut extra bound coverage)

private theorem thin {i j : Flag precedes} : Subsingleton ((inverseShape precedes).Edge i j) := by
  change Subsingleton (ULift (PLift (j.vertices.Sublist i.vertices ∧ j.vertices.length < i.vertices.length)))
  exact ⟨fun ⟨⟨_⟩⟩ ⟨⟨_⟩⟩ => rfl⟩

local notation "I" => catalogue arity cell precedes boundary input cut boundaryBound
local notation "A" => laws arity cell precedes boundary input cut boundaryBound
local notation "R" => SignatureNativeScopedReedyRoofDiagram.completedShape arity cell I A cut extra
  (@thin _ precedes) bound coverage smallArity smallSlots
local notation "D" => SignatureNativeScopedReedyStationaryDiagram.diagram arity cell I A cut extra
  (@thin _ precedes) bound coverage smallArity smallSlots lines

def completedData : SignatureInverseFlagFunctors.Data precedes (category arity cell X Y) :=
  ⟨(R).sort, (R).arrow, (R).arrow_compose⟩

def endData (side : Bool) : SignatureInverseFlagFunctors.Data precedes (category arity cell X Y) :=
  ⟨((D).endpoints side).sort, ((D).endpoints side).arrow, ((D).endpoints side).arrow_compose⟩

def commonData : SignatureInverseFlagFunctors.Data precedes (category arity cell X Y) :=
  ⟨(D).common.sort, (D).common.arrow, (D).common.arrow_compose⟩

local notation "Complete" => completedData arity cell precedes boundary input cut boundaryBound extra bound coverage
  smallArity smallSlots
local notation "Ends" => endData arity cell precedes boundary input cut boundaryBound extra bound coverage smallArity smallSlots lines
local notation "Common" => commonData arity cell precedes boundary input cut boundaryBound extra bound coverage smallArity smallSlots lines

def evaluates (side : Bool) : Transformation (SignatureInverseFlagFunctors.functor Common)
    (SignatureInverseFlagFunctors.functor (Ends side)) :=
  SignatureInverseFlagFunctors.transformation Common (Ends side) ((D).evaluation side)
    (fun edge => (D).evaluation_natural edge side)

private def completion : Transformation (SignatureInverseFlagFunctors.functor (SignatureInverseFlagFunctors.fromFunctor input))
    (SignatureInverseFlagFunctors.functor Complete) :=
  SignatureInverseFlagFunctors.transformation (SignatureInverseFlagFunctors.fromFunctor input) Complete
    (SignatureNativeScopedReedyRoofDiagram.lower arity cell I A cut extra (@thin _ precedes) bound coverage smallArity smallSlots)
    (fun edge => (SignatureNativeScopedReedyRoofDiagram.lower_natural arity cell I A cut extra
      (@thin _ precedes) bound coverage smallArity smallSlots edge).symm)

private theorem sameLower : SignatureInverseFlagFunctors.functor Complete = SignatureInverseFlagFunctors.functor (Ends false) :=
  congrArg SignatureInverseFlagFunctors.functor (SignatureInverseFlagFunctors.Data.ext
    (funext fun i => (SignatureNativeScopedReedyStationaryDiagram.lower_roof arity cell I A cut extra
      (@thin _ precedes) bound coverage smallArity smallSlots lines i).symm)
    (fun edge => (SignatureNativeScopedReedyStationaryDiagram.lower_arrow arity cell I A cut extra
      (@thin _ precedes) bound coverage smallArity smallSlots lines edge).symm))

private def retag {J H : PrincipalMatching.SortCategory} {a b c d : Functor J H}
    (source : a = b) (target : c = d) (move : Transformation a c) : Transformation b d :=
  source ▸ target ▸ move

private theorem retag_read {J H : PrincipalMatching.SortCategory} {a b c d : Functor J H}
    (source : a = b) (target : c = d) (move : Transformation a c) (i : J.Obj) :
    HEq ((retag source target move).component i) (move.component i) := by
  cases source
  cases target
  rfl

def toLower : Transformation input (SignatureInverseFlagFunctors.functor (Ends false)) :=
  retag (SignatureInverseFlagFunctors.functor_from input)
    (sameLower arity cell precedes boundary input cut boundaryBound extra bound coverage smallArity smallSlots lines)
    (completion arity cell precedes boundary input cut boundaryBound extra bound coverage smallArity smallSlots)

theorem toLower_kept (i : Flag precedes) (hit : (I).rank i < cut) :
    HEq ((toLower arity cell precedes boundary input cut boundaryBound extra bound coverage smallArity smallSlots lines).component i)
      ((category arity cell X Y).id (input.obj i)) :=
  (retag_read (SignatureInverseFlagFunctors.functor_from input)
    (sameLower arity cell precedes boundary input cut boundaryBound extra bound coverage smallArity smallSlots lines)
    (completion arity cell precedes boundary input cut boundaryBound extra bound coverage smallArity smallSlots) i).trans
      (SignatureNativeScopedReedyRoofDiagram.kept_lower arity cell I A cut extra (@thin _ precedes)
        bound coverage smallArity smallSlots i hit)

/-- A full simplicial comparison from the original flag diagram to the
    upper endpoint. All three transformations are identities on retained
    flags, and the relative lines supply the entire motion. -/
theorem homotopy : SimplicialZigzag input (SignatureInverseFlagFunctors.functor (Ends true)) :=
  .trans (.step (Nerve.transformationHomotopy
    (toLower arity cell precedes boundary input cut boundaryBound extra bound coverage smallArity smallSlots lines)))
    (.trans (.reverse (.step (Nerve.transformationHomotopy
      (evaluates arity cell precedes boundary input cut boundaryBound extra bound coverage smallArity smallSlots lines false))))
      (.step (Nerve.transformationHomotopy
        (evaluates arity cell precedes boundary input cut boundaryBound extra bound coverage smallArity smallSlots lines true))))

theorem evaluate_kept (i : Flag precedes) (hit : (I).rank i < cut) (side : Bool) :
    HEq ((evaluates arity cell precedes boundary input cut boundaryBound extra bound coverage smallArity smallSlots lines side).component i)
      ((category arity cell X Y).id (input.obj i)) :=
  SignatureNativeScopedReedyStationaryDiagram.kept_evaluation arity cell I A cut extra (@thin _ precedes)
    bound coverage smallArity smallSlots lines i hit side

section Boundary
set_option quotPrecheck false

open SignatureNativeRoofDiagramLifting (fixedCategory includeFixed flag_boundary_reads)

local notation "Fix" => (SignatureSubdivisionBoundaryAnchor.OnBoundary boundary : Flag precedes → Prop)
local notation "FixedCategory" => @fixedCategory (SignatureSubdivisionBoundaryAnchor.category precedes) Fix
local notation "Into" => @includeFixed (SignatureSubdivisionBoundaryAnchor.category precedes) Fix
local notation "OldBoundary" => (Into).comp input

private theorem fixed_rank (i : Flag precedes) (hit : Fix i) : (I).rank i < cut :=
  (SignatureSubdivisionBoundaryCatalogue.boundary_iff arity cell precedes boundary input cut boundaryBound i).mpr hit

local notation "Rank" => fixed_rank arity cell precedes boundary input cut boundaryBound

theorem end_boundary (side : Bool) :
    (Into).comp (SignatureInverseFlagFunctors.functor (Ends side)) = OldBoundary :=
  flag_boundary_reads precedes Fix input (Ends side)
    (fun i hit => SignatureNativeScopedReedyStationaryDiagram.kept_end arity cell I A cut extra (@thin _ precedes)
      bound coverage smallArity smallSlots lines i (Rank i hit) side)
    (fun {i _} edge hit _ => SignatureNativeScopedReedyStationaryDiagram.kept_end_arrow arity cell I A cut extra (@thin _ precedes)
      bound coverage smallArity smallSlots lines edge (Rank i hit) side)

theorem common_boundary :
    (Into).comp (SignatureInverseFlagFunctors.functor Common) = OldBoundary :=
  flag_boundary_reads precedes Fix input Common
    (fun i hit => SignatureNativeScopedReedyStationaryDiagram.kept_common arity cell I A cut extra (@thin _ precedes)
      bound coverage smallArity smallSlots lines i (Rank i hit))
    (fun {i _} edge hit _ => SignatureNativeScopedReedyStationaryDiagram.kept_common_arrow arity cell I A cut extra (@thin _ precedes)
      bound coverage smallArity smallSlots lines edge (Rank i hit))

/-- The comparison to the completion is constant on every simplex
    of the actual prescribed boundary, with any simplicial time. -/
theorem toLower_homotopy_fixed {d : Nat} (simplex : Nerve.Simplex FixedCategory d) (time : Nerve.OrdinalMap d 1) :
    (Nerve.transformationHomotopy
      (toLower arity cell precedes boundary input cut boundaryBound extra bound coverage smallArity smallSlots lines)).value
      (Nerve.map Into simplex) time = Nerve.map OldBoundary simplex :=
  Nerve.transformationHomotopy_fixed Into OldBoundary
    (toLower arity cell precedes boundary input cut boundaryBound extra bound coverage smallArity smallSlots lines)
    rfl (end_boundary arity cell precedes boundary input cut boundaryBound extra bound coverage smallArity smallSlots lines false)
    (fun i => toLower_kept arity cell precedes boundary input cut boundaryBound extra bound coverage
      smallArity smallSlots lines i.val (Rank i.val i.property)) simplex time

/-- Both evaluations are constant on the same full boundary nerve. -/
theorem evaluate_homotopy_fixed (side : Bool) {d : Nat}
    (simplex : Nerve.Simplex FixedCategory d) (time : Nerve.OrdinalMap d 1) :
    (Nerve.transformationHomotopy
      (evaluates arity cell precedes boundary input cut boundaryBound extra bound coverage smallArity smallSlots lines side)).value
      (Nerve.map Into simplex) time = Nerve.map OldBoundary simplex :=
  Nerve.transformationHomotopy_fixed Into OldBoundary
    (evaluates arity cell precedes boundary input cut boundaryBound extra bound coverage smallArity smallSlots lines side)
    (common_boundary arity cell precedes boundary input cut boundaryBound extra bound coverage smallArity smallSlots lines)
    (end_boundary arity cell precedes boundary input cut boundaryBound extra bound coverage smallArity smallSlots lines side)
    (fun i => evaluate_kept arity cell precedes boundary input cut boundaryBound extra bound coverage
      smallArity smallSlots lines i.val (Rank i.val i.property) side) simplex time

end Boundary

end
end NatCubical.Glue.Sections.SignatureNativeScopedReedyFlagComparison
