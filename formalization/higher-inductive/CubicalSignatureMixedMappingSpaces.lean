import CubicalSignatureHypercoverLocalization
import CubicalSignatureVaryingMixedDescent
import CubicalSignatureVaryingMixedCocycles

namespace NatCubical.Glue.Sections.SignatureMixedMappingSpaces

open PrincipalMatching PrincipalMatching.DecodedConstructors ProfileCompiler Independent AppendConstruction
open PrefixLimits.CoverModels.OperationalHypercovers (Cocycle)
open PrefixLimits.CoverModels.RoofLocalization (Functor Inverse)
open PrefixLimits.CoverModels.GuardedDerivedInitiality (centerCocycle centerRefinement)
open DeclarativeRaw.Named (Names)
open SignatureKaposiKovacsSyntax (Scope)
open SignatureMemberChartDescent (DegreewiseSurjective)
open SignatureMixedParametricInitiality (Frame Seeds)
open SignatureVaryingMixedModels (Model Hom Under)
open SignatureVaryingMixedCovers (Cover hypercovers underHypercovers)
open SignatureVaryingMixedDescent (Matches SeedSquare global global_reads global_unique seedSquare_of_surjective)
open SignatureHypercoverLocalization (ofRoof refine_eq includeGraphs inverts extend evaluate_inverse fraction)
open SignatureHypercoverSpanComposition (graph)

universe m u

noncomputable section

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}

set_option hygiene false in
local notation "Stage" => AdaptiveSequential.Stage (VarLabel := VarLabel) (Token := Token) C sorts sortEq

variable {original terminal : Stage} (chain : AdaptiveSequential.Chain original terminal)
  {finish : Scope.{u}} (seeds : Seeds original finish)

set_option hygiene false in
local notation "MixedCovers" => hypercovers chain seeds
set_option hygiene false in
local notation "Mixed" => SignatureVaryingMixedModels.category chain seeds
set_option hygiene false in
local notation "FrameCovers" => SignatureMixedFramePullbacks.hypercovers finish
set_option hygiene false in
local notation "Project" => SignatureVaryingMixedModels.forget chain seeds

def mixedComponents : SortCategory := SignatureHypercoverLocalization.category (MixedCovers)

def chartComponents (finish : Scope.{u}) : SortCategory :=
  SignatureHypercoverLocalization.category (SignatureMixedFramePullbacks.hypercovers finish)

variable {first last : Model chain seeds}

def chartRoof (roof : Cocycle (D := Mixed) (fun f => Cover f) first last) :
    Cocycle (D := Frame.category finish) (SignatureMixedFramePullbacks.ChartCover (finish := finish)) first.frame last.frame :=
  ⟨roof.apex.frame, roof.left.chart, roof.right.chart, roof.cover.chart⟩

def chartRoofs (first last : Model chain seeds) : Functor
    (Cocycle.category (D := Mixed) (fun f => Cover f) first last)
    (Cocycle.category (D := Frame.category finish) (SignatureMixedFramePullbacks.ChartCover (finish := finish)) first.frame last.frame) where
  obj := chartRoof chain seeds
  map move := ⟨move.value.chart, congrArg Hom.chart move.left, congrArg Hom.chart move.right⟩
  map_id _ := rfl
  map_comp _ _ := rfl

private theorem chartInverts {first last : Model chain seeds} (arrow : Hom chain seeds first last) (marked : Cover arrow) :
    Nonempty (Inverse (((Project).comp (includeGraphs (FrameCovers))).map arrow)) :=
  ⟨inverts (FrameCovers) arrow.chart marked.chart⟩

/-- The projection to native charts is defined on the actual localized components, not just
    on a chosen strict representative of the ordinary map. -/
def project : Functor (mixedComponents chain seeds) (chartComponents finish) :=
  extend (MixedCovers) ((Project).comp (includeGraphs (FrameCovers))) (chartInverts chain seeds)

theorem project_roof (roof : Cocycle (D := Mixed) (fun f => Cover f) first last) :
    (project chain seeds).map (ofRoof roof) = ofRoof (chartRoof chain seeds roof) :=
  (evaluate_inverse ((Project).comp (includeGraphs (FrameCovers))) (chartInverts chain seeds) roof
    (inverts (FrameCovers) roof.left.chart roof.cover.chart)).trans (fraction (FrameCovers) (chartRoof chain seeds roof)).symm

variable (roof : Cocycle (D := Mixed) (fun f => Cover f) first last)

/-- A mixed roof with literal Čech compatibility and the descended seed square represents
    its actual global graph. This criterion compares the original row functions too. -/
theorem graph_of_descent (matched : Matches roof.left roof.right)
    (compatible : SeedSquare roof.left roof.cover roof.right matched) :
    ∃ global : Hom chain seeds first last,
      Hom.thenMap roof.left global = roof.right ∧ ofRoof roof = (includeGraphs (MixedCovers)).map global ∧
      ∀ other : Hom chain seeds first last, Hom.thenMap roof.left other = roof.right → other = global := by
  let selected := global roof.left roof.cover roof.right matched compatible
  have selectedAt := global_reads roof.left roof.cover roof.right matched compatible
  refine ⟨selected, selectedAt, ?_, fun other read => global_unique roof.left roof.cover roof.right matched compatible other read⟩
  exact refine_eq (show Cocycle.Refinement (D := Mixed) (fun f => Cover f) roof (graph (MixedCovers) selected) from
    ⟨roof.left, (SignatureVaryingMixedModels.category chain seeds).then_id roof.left, selectedAt⟩)

theorem graph_of_cech (matched : Matches roof.left roof.right)
    (seedOnto : ∀ sort, DegreewiseSurjective ((seeds.map roof.left.chart).1.component sort)) :
    ∃ global : Hom chain seeds first last,
      Hom.thenMap roof.left global = roof.right ∧ ofRoof roof = (includeGraphs (MixedCovers)).map global ∧
      ∀ other : Hom chain seeds first last, Hom.thenMap roof.left other = roof.right → other = global :=
  graph_of_descent chain seeds roof matched (seedSquare_of_surjective roof.left roof.cover roof.right matched seedOnto)

variable (start : Frame finish)

def underComponents : SortCategory := SignatureHypercoverLocalization.category (underHypercovers chain seeds start)

/-- The strict graph is the unique connected component of every relative mixed mapping nerve
    from the free object. Higher degrees are contracted by the existing `underContraction`. -/
theorem under_initial (target : Under chain seeds start) :
    ∃ center : (underComponents chain seeds start).Hom (Under.free start) target,
      ∀ other : (underComponents chain seeds start).Hom (Under.free start) target, other = center := by
  let point := Under.initialPoint (chain := chain) (seeds := seeds) start
  let cover := fun {A B : Under chain seeds start} (arrow : Under.Arrow A B) => Cover arrow.model
  let marked := (underHypercovers chain seeds start).identities (Under.free start)
  refine ⟨ofRoof (centerCocycle point (fun move => cover move) marked target), ?_⟩
  intro other
  exact Quotient.inductionOn other fun ordinary => (refine_eq (centerRefinement point (fun move => cover move) marked target ordinary)).symm

end
end NatCubical.Glue.Sections.SignatureMixedMappingSpaces
