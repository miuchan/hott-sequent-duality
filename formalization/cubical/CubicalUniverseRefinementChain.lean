import CubicalUniverseCoverRefinement

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.UniverseComposition

open BoundSides (Dimension)
open DependentKan (Exterior)
open DependentPaths (endpointSite)
open MixedSubstitution (Code insertFace liftDimension)
open Russell.UATransport (intervalProduct)

variable {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
variable {registry : Conversions}

/-- Every written child has a specified parent row. For each parent, its own children cover it. -/
structure TableRefinement (coarse : Fin coarseArity → Exterior context) (fine : Fin fineArity → Exterior context) where
  parent : Fin fineArity → Fin coarseArity
  included : ∀ i {d} (site : context.At d), (fine i).face.holds site → (coarse (parent i)).face.holds site
  exhaustive : ∀ i {d} (site : context.At d), (coarse i).face.holds site →
    ∃ j, parent j = i ∧ (fine j).face.holds site

namespace TableRefinement

variable {coarse : Fin coarseArity → Exterior context} {fine : Fin fineArity → Exterior context}
variable {finest : Fin finestArity → Exterior context}

/-- Keep the guards assigned to the selected parent row, masking out all other rows. -/
def childGuards (parents : Fin fineArity → Fin coarseArity) (guards : Fin fineArity → Dimension d)
    (parent : Fin coarseArity) (child : Fin fineArity) : Dimension d :=
  if parents child = parent then guards child else .bottom

private theorem scoped_bottom (scope : Telescope context count) (site : context.At d) :
    ¬ (Exterior.scoped scope .bottom).face.holds site := by
  change (NeutralSpines.DimensionCode.ofExpression
    ((.bottom : Dimension scope.dimensionCount).subst (scope.dimensionSub site))).val.erase.eval
      ([].contains : CCHMGeometry.Literal → Bool) = true → False
  rw [NeutralSpines.DimensionCode.ofExpression_eval]
  exact Bool.noConfusion

/-- The finite guard test checks coverage separately for every supplied parent index. -/
def of_guard_checks (scope : Telescope context count) (coarse : Fin coarseArity → Dimension scope.dimensionCount)
    (fine : Fin fineArity → Dimension scope.dimensionCount) (parents : Fin fineArity → Fin coarseArity)
    (checked : ∀ i, GeneratedGuard.checkEquality (.face (coarse i))
      (.face (FaceRefinement.joinGuards (childGuards parents fine i))) = true) :
    TableRefinement (fun i => Exterior.scoped scope (coarse i)) (fun j => Exterior.scoped scope (fine j)) :=
  let certificate := fun i => FaceRefinement.of_guard_check scope (coarse i) (childGuards parents fine i) (checked i)
  { parent := parents
    included := fun j {_} site active => (certificate (parents j)).included j site (by
      rw [childGuards, ite_eq_left rfl]
      exact active)
    exhaustive := fun i {_} site active => by
      obtain ⟨j, onGroup⟩ := (certificate i).exhaustive site active
      by_cases selected : parents j = i
      · exact ⟨j, selected, by simpa only [childGuards, ite_eq_left selected] using onGroup⟩
      · exact (scoped_bottom scope site (by simpa only [childGuards, ite_eq_right selected] using onGroup)).elim }

theorem cover_iff (refinement : TableRefinement coarse fine) (site : context.At d) :
    (DependentKan.cover coarse).holds site ↔ (DependentKan.cover fine).holds site := by
  constructor
  · rintro ⟨i, active⟩
    obtain ⟨j, _, onChild⟩ := refinement.exhaustive i site active
    exact ⟨j, onChild⟩
  · rintro ⟨i, active⟩
    exact ⟨refinement.parent i, refinement.included i site active⟩

def thenRefine (first : TableRefinement coarse fine) (next : TableRefinement fine finest) :
    TableRefinement coarse finest where
  parent i := first.parent (next.parent i)
  included i {_} site active := first.included (next.parent i) site (next.included i site active)
  exhaustive i {_} site active := by
    obtain ⟨middle, parentMiddle, onMiddle⟩ := first.exhaustive i site active
    obtain ⟨leaf, parentLeaf, onLeaf⟩ := next.exhaustive middle site onMiddle
    exact ⟨leaf, (congrArg first.parent parentLeaf).trans parentMiddle, onLeaf⟩

theorem overParent {parent : Face context} (first : FaceRefinement parent coarse) (next : TableRefinement coarse fine) :
    FaceRefinement parent fine where
  included i {_} site active := first.included (next.parent i) site (next.included i site active)
  exhaustive site active := (next.cover_iff site).mp (first.exhaustive site active)

def into (refinement : TableRefinement coarse fine) (index : Fin fineArity) :
    Map (fine index).face.context (coarse (refinement.parent index)).face.context :=
  insertFace (forgetFace (fine index).face) (coarse (refinement.parent index)).face
    fun site => refinement.included index site.val site.property

/-- The typed composed inclusion is exactly the direct inclusion. -/
theorem into_then (first : TableRefinement coarse fine) (next : TableRefinement fine finest) (index : Fin finestArity) :
    (next.into index).thenMap (first.into (next.parent index)) = (first.thenRefine next).into index := rfl

def restrictRow (scope : Telescope context count) (refinement : TableRefinement coarse fine) (index : Fin fineArity)
    (wall : CodeTerm (.dimension (.face scope (coarse (refinement.parent index)).face))) :
    CodeTerm (.dimension (.face scope (fine index).face)) :=
  CodeTerm.substitute (.dimension (.face scope (fine index).face))
    (Code.factor (.dimension (.face scope (coarse (refinement.parent index)).face)) (liftDimension (refinement.into index)))
    wall

/-- Rebuilding a side through an intermediate table or directly through the composed
refinement has a source derivation. In each step the composition dimension is lifted. -/
theorem restrict_then (first : TableRefinement coarse fine) (next : TableRefinement fine finest) (index : Fin finestArity)
    (wall : CodeTerm (.dimension (.face scope (coarse (first.parent (next.parent index))).face))) :
    CodeEquation registry (next.restrictRow scope index (first.restrictRow scope (next.parent index) wall))
      ((first.thenRefine next).restrictRow scope index wall) := by
  exact CodeEquation.fuse_factors _ _ (liftDimension (first.into (next.parent index)))
    (liftDimension (next.into index)) wall

theorem restrict_parent {parent : Face context} (coarseRules : Rules scope coarseArity) (fineRules : Rules scope fineArity)
    (first : FaceRefinement parent coarseRules.faces) (next : TableRefinement coarseRules.faces fineRules.faces)
    (wall : CodeTerm (.dimension (.face scope parent))) (index : Fin fineArity) :
    CodeEquation registry (next.restrictRow scope index (first.wallTerms coarseRules wall (next.parent index)))
      ((overParent first next).wallTerms fineRules wall index) := by
  exact CodeEquation.fuse_factors _ _ (liftDimension (first.into (next.parent index)))
    (liftDimension (next.into index)) wall

end TableRefinement

/-- A finite sequence of written refinements retains each source table and its child-to-parent map. -/
inductive RefinementChain (scope : Telescope context count) (parent : Face context) :
    {arity : Nat} → Rules scope arity → Type 1
  | initial (rules : Rules scope arity) : FaceRefinement parent rules.faces → RefinementChain scope parent rules
  | refine {earlier : Rules scope earlierArity} {next : Rules scope nextArity} :
      RefinementChain scope parent earlier → TableRefinement earlier.faces next.faces → RefinementChain scope parent next

namespace RefinementChain

variable {parent : Face context} {rules : Rules scope arity}

theorem direct : {arity : Nat} → {rules : Rules scope arity} → RefinementChain scope parent rules →
    FaceRefinement parent rules.faces
  | _, _, .initial _ first => first
  | _, _, .refine prior step => step.overParent prior.direct

def stagedWalls (wall : CodeTerm (.dimension (.face scope parent))) :
    {arity : Nat} → {rules : Rules scope arity} → RefinementChain scope parent rules →
    (i : Fin arity) → CodeTerm (rules.sideScope i)
  | _, rules, .initial _ first => first.wallTerms rules wall
  | _, _, .refine prior step => fun i => step.restrictRow scope i (stagedWalls wall prior (step.parent i))

/-- At any finite depth, the iterated written wall is source-equal to the direct restriction. -/
theorem wall_equation (chain : RefinementChain scope parent rules) (wall : CodeTerm (.dimension (.face scope parent)))
    (index : Fin arity) :
    CodeEquation registry (stagedWalls wall chain index) (chain.direct.wallTerms rules wall index) := by
  induction chain with
  | initial rules first => exact .refl _
  | @refine _ _ earlier next prior step ih =>
    let localScope := next.sideScope index
    let before := earlier.sideScope (step.parent index)
    exact (CodeEquation.substitute localScope (Code.factor before (liftDimension (step.into index)))
      (ih (step.parent index))).trans
      (step.restrict_parent earlier next prior.direct wall index)

/-- The staged table is accepted with the exact code of the direct compilation. -/
theorem elaborates (chain : RefinementChain scope parent rules) {cap : CodeTerm scope}
    {wall : CodeTerm (.dimension (.face scope parent))}
    {capCode : Map context Codes} {wallCode : Map (intervalProduct parent.context) Codes}
    (capRead : Elaborates registry cap capCode) (wallRead : Elaborates registry wall wallCode)
    (lower : (endpointSite parent.context false).thenMap wallCode = (forgetFace parent).thenMap capCode) :
    Elaborates registry (.compose rules cap (stagedWalls wall chain)) (compose (chain.direct.boundary lower)) := by
  have compared := CodeEquation.compose (registry := registry) rules (.refl cap) (chain.wall_equation wall)
  exact (compared.elaborates_iff _).mpr (chain.direct.elaborates rules capRead wallRead lower)

/-- The same reusable code and chosen decoding result from any two chains over the same parent. -/
theorem common_reuse (left : RefinementChain scope parent rules) {other : Rules scope otherArity}
    (right : RefinementChain scope parent other) {cap : CodeTerm scope}
    {wall : CodeTerm (.dimension (.face scope parent))}
    {capCode : Map context Codes} {wallCode : Map (intervalProduct parent.context) Codes}
    (capRead : Elaborates registry cap capCode) (wallRead : Elaborates registry wall wallCode)
    (lower : (endpointSite parent.context false).thenMap wallCode = (forgetFace parent).thenMap capCode) :
    ∃ code : Map context Codes,
      (CodeTerm.compose rules cap (stagedWalls wall left)).reuse registry = some ⟨code, DependentRussell.form code⟩ ∧
      (CodeTerm.compose other cap (stagedWalls wall right)).reuse registry = some ⟨code, DependentRussell.form code⟩ := by
  refine ⟨compose (left.direct.boundary lower), CodeTerm.reuse_exact (left.elaborates capRead wallRead lower), ?_⟩
  rw [FaceRefinement.compiled_eq rules other left.direct right.direct capRead wallRead lower]
  exact CodeTerm.reuse_exact (right.elaborates capRead wallRead lower)

end RefinementChain

namespace RefinementExample

open PresheafNat (terminal)

private abbrev signedScope := Telescope.dimension (.empty terminal)
private def name : Fin signedScope.dimensionCount := ⟨0, by decide⟩

private def joined (_ : Fin 1) : Dimension signedScope.dimensionCount := .join (.literal name false) (.literal name true)
private def split (i : Fin 2) : Dimension signedScope.dimensionCount := .literal name (i == 1)
private def reversed (i : Fin 2) : Dimension signedScope.dimensionCount := .literal name (i == 0)
private def swap (i : Fin 2) : Fin 2 := if i == 0 then 1 else 0

private def separate : TableRefinement (fun i => Exterior.scoped signedScope (joined i))
    (fun j => Exterior.scoped signedScope (split j)) :=
  TableRefinement.of_guard_checks signedScope joined split (fun _ => 0) fun i => by
    have origin : i = 0 := Subsingleton.elim _ _
    subst i
    decide +kernel

private def reorder : TableRefinement (fun i => Exterior.scoped signedScope (split i))
    (fun j => Exterior.scoped signedScope (reversed j)) :=
  TableRefinement.of_guard_checks signedScope split reversed swap fun i => by
    exact Fin.cases (by decide +kernel) (fun j => Fin.cases (by decide +kernel) (fun k => k.elim0) j) i

/-- A written boundary can first be split and then have its rows exchanged. -/
theorem split_and_reverse (site : (intervalProduct terminal).At d) :
    (DependentKan.cover (fun i => Exterior.scoped signedScope (joined i))).holds site ↔
      (DependentKan.cover (fun j => Exterior.scoped signedScope (reversed j))).holds site :=
  (separate.thenRefine reorder).cover_iff site

end RefinementExample

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.UniverseComposition
