import CubicalUniverseCrossCoverEquality
import CubicalGeneratedGuardComparison

namespace NatCubical.Glue.Sections.MixedSubstitution.Code

/-- Each component of a mixed substitution is recovered from its actual map of telescopes. -/
theorem factor_eq {source target : Presheaf.{0}} {scope : ReflectedTelescope.Telescope target count}
    {map : Map source target} (written : Code source scope map) : factor scope map = written := by
  induction written with
  | parameters => rfl
  | @term target count type before earlier earlierCode field ih =>
    obtain ⟨member, indexed⟩ := field
    have same : member.thenMap type.family.projection = before := Map.equal_of_apply_eq fun site => indexed site
    cases same
    rw [factor, ih]
    rfl
  | dimension earlierCode coordinate ih =>
    exact congrArg (fun code => Code.dimension code coordinate) ih
  | face earlierCode active ih =>
    exact congrArg (fun code => Code.face code active) ih

end NatCubical.Glue.Sections.MixedSubstitution.Code

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.UniverseComposition

open BoundSides (CubeSub Dimension)
open DependentKan (Exterior)
open DependentPaths (endpointSite genericSite generic_endpoint)
open MixedSubstitution (Code insertFace liftDimension)
open Russell.UATransport (intervalProduct)

variable {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
variable {registry : Conversions}

namespace CodeEquation

theorem fuse_factors {middle target : Presheaf.{0}} (middleScope : Telescope middle middleCount)
    (targetScope : Telescope target targetCount) (earlier : Map middle context) (later : Map target middle)
    (term : CodeTerm scope) :
    CodeEquation registry (.substitute targetScope (Code.factor middleScope later)
      (.substitute middleScope (Code.factor scope earlier) term))
      (.substitute targetScope (Code.factor scope (later.thenMap earlier)) term) := by
  have fused := CodeEquation.fuse (registry := registry) targetScope
    (Code.factor scope earlier) (Code.factor middleScope later) term
  simpa only [Code.factor_eq ((Code.factor scope earlier).precompose later)] using fused

end CodeEquation

/-- A finite written face table covers exactly the common exterior face. -/
structure FaceRefinement (parent : Face context) (faces : Fin arity → Exterior context) : Prop where
  included : ∀ index {d} (site : context.At d), (faces index).face.holds site → parent.holds site
  exhaustive : ∀ {d} (site : context.At d), parent.holds site → (DependentKan.cover faces).holds site

namespace FaceRefinement

variable {parent : Face context} {faces : Fin arity → Exterior context}

def joinGuards {d : Nat} : {size : Nat} → (Fin size → Dimension d) → Dimension d
  | 0, _ => .bottom
  | n+1, guards => .join (guards 0) (joinGuards (size := n) (fun i => guards i.succ))

theorem joinGuards_holds (guards : Fin arity → Dimension d) (sub : CubeSub d e) :
    (Extent.formula (joinGuards guards)).holds sub ↔ ∃ index, (Extent.formula (guards index)).holds sub := by
  induction arity with
  | zero =>
    exact ⟨fun impossible => False.elim (Bool.noConfusion impossible), fun ⟨index, _⟩ => index.elim0⟩
  | succ n ih =>
    rw [joinGuards, ← Extent.formula_union]
    change (Extent.formula (guards 0)).holds sub ∨
      (Extent.formula (joinGuards (fun (i : Fin n) => guards i.succ))).holds sub ↔ _
    rw [ih]
    constructor
    · rintro (root | ⟨index, active⟩)
      · exact ⟨0, root⟩
      · exact ⟨index.succ, active⟩
    · rintro ⟨index, active⟩
      exact Fin.cases (fun root => Or.inl root) (fun i found => Or.inr ⟨i, found⟩) index active

private theorem scoped_holds (scope : Telescope context count) (guard : Dimension scope.dimensionCount)
    (site : context.At d) :
    (Exterior.scoped scope guard).face.holds site ↔ (Extent.formula guard).holds (scope.dimensionSub site) := by
  rw [Extent.formula_holds]
  change (NeutralSpines.DimensionCode.ofExpression (guard.subst (scope.dimensionSub site))).val.erase.eval
      ([].contains : CCHMGeometry.Literal → Bool) = true ↔ _
  rw [NeutralSpines.DimensionCode.ofExpression_eval]
  rfl

/-- The finite De Morgan guard comparison certifies a written refinement in any mixed telescope. -/
theorem of_guard_check (scope : Telescope context count) (parent : Dimension scope.dimensionCount)
    (guards : Fin arity → Dimension scope.dimensionCount)
    (checked : GeneratedGuard.checkEquality (.face parent) (.face (joinGuards guards)) = true) :
    FaceRefinement (Exterior.scoped scope parent).face (fun i => Exterior.scoped scope (guards i)) := by
  have extent := (GeneratedGuard.checkEquality_iff _ _).mp checked
  have covered {d : Nat} (site : context.At d) :
      (Exterior.scoped scope parent).face.holds site ↔ ∃ i, (Exterior.scoped scope (guards i)).face.holds site := by
    have equalAt : (Extent.formula parent).holds (scope.dimensionSub site) ↔
        (Extent.formula (joinGuards guards)).holds (scope.dimensionSub site) :=
      Iff.of_eq (congrArg (fun face : Extent scope.dimensionCount => face.holds (scope.dimensionSub site)) extent)
    exact (scoped_holds scope parent site).trans (equalAt.trans ((joinGuards_holds guards _).trans
      ⟨fun ⟨i, active⟩ => ⟨i, (scoped_holds scope (guards i) site).mpr active⟩,
        fun ⟨i, active⟩ => ⟨i, (scoped_holds scope (guards i) site).mp active⟩⟩))
  exact ⟨fun i {_} site active => (covered site).mpr ⟨i, active⟩, fun {_} site active => (covered site).mp active⟩

def into (refinement : FaceRefinement parent faces) (index : Fin arity) : Map (faces index).face.context parent.context :=
  insertFace (forgetFace (faces index).face) parent fun site => refinement.included index site.val site.property

/-- Restrict one whole source line on the parent face to each written child face. -/
def wallTerms (rules : Rules scope arity) (refinement : FaceRefinement parent rules.faces)
    (wall : CodeTerm (.dimension (.face scope parent))) : (index : Fin arity) → CodeTerm (rules.sideScope index) :=
  fun index => .substitute (rules.sideScope index)
    (Code.factor (.dimension (.face scope parent)) (liftDimension (refinement.into index))) wall

def wallCodes (refinement : FaceRefinement parent faces) (wall : Map (intervalProduct parent.context) Codes) : Walls faces :=
  fun index => (liftDimension (refinement.into index)).thenMap wall

theorem overlap_equation (leftRules : Rules scope leftArity) (rightRules : Rules scope rightArity)
    (left : FaceRefinement parent leftRules.faces) (right : FaceRefinement parent rightRules.faces)
    (wall : CodeTerm (.dimension (.face scope parent))) (i : Fin leftArity) (j : Fin rightArity) :
    CodeEquation registry
      (CrossCover.restrictLeft scope (leftRules.faces i).face (rightRules.faces j).face (wallTerms leftRules left wall i))
      (CrossCover.restrictRight scope (leftRules.faces i).face (rightRules.faces j).face (wallTerms rightRules right wall j)) := by
  let first := (leftRules.faces i).face
  let next := (rightRules.faces j).face
  let refined := CrossCover.overlapScope scope first next
  have leftFuse := CodeEquation.fuse_factors (registry := registry) (leftRules.sideScope i) refined
    (liftDimension (left.into i)) (liftDimension (forgetFace (next.pull (forgetFace first)))) wall
  have rightFuse := CodeEquation.fuse_factors (registry := registry) (rightRules.sideScope j) refined
    (liftDimension (right.into j)) (liftDimension (next.contextMap (forgetFace first))) wall
  exact leftFuse.trans rightFuse.symm

/-- The cap equation and one source wall suffice to construct the cross-table source evidence. -/
theorem agreement (leftRules : Rules scope leftArity) (rightRules : Rules scope rightArity)
    (left : FaceRefinement parent leftRules.faces) (right : FaceRefinement parent rightRules.faces)
    {leftCap rightCap : CodeTerm scope} (cap : CodeEquation registry leftCap rightCap)
    (wall : CodeTerm (.dimension (.face scope parent))) :
    CrossCoverAgreement registry leftRules rightRules leftCap rightCap
      (wallTerms leftRules left wall) (wallTerms rightRules right wall) where
  cap := cap
  extent site := ⟨fun ⟨i, active⟩ => right.exhaustive site (left.included i site active),
    fun ⟨j, active⟩ => left.exhaustive site (right.included j site active)⟩
  overlap := overlap_equation leftRules rightRules left right wall

theorem boundary (refinement : FaceRefinement parent faces) {cap : Map context Codes}
    {wall : Map (intervalProduct parent.context) Codes}
    (lower : (endpointSite parent.context false).thenMap wall = (forgetFace parent).thenMap cap) :
    Boundary cap (refinement.wallCodes wall) where
  lower index site := by
    let piece := refinement.wallCodes wall index
    let base := (faces index).face.context
    have endpoint := (piece.natural (genericSite base site) (CubeSub.close false)).trans
      (congrArg piece.apply (generic_endpoint base site false))
    exact endpoint.trans (congrArg (fun map => map.apply ((refinement.into index).apply site)) lower)
  overlap _ _ _ _ _ := rfl

/-- Any such face table is accepted from the same checked source cap and line and its original lower boundary. -/
theorem elaborates (rules : Rules scope arity) (refinement : FaceRefinement parent rules.faces)
    {cap : CodeTerm scope} {wall : CodeTerm (.dimension (.face scope parent))}
    {capCode : Map context Codes} {wallCode : Map (intervalProduct parent.context) Codes}
    (capRead : Elaborates registry cap capCode) (wallRead : Elaborates registry wall wallCode)
    (lower : (endpointSite parent.context false).thenMap wallCode = (forgetFace parent).thenMap capCode) :
    Elaborates registry (.compose rules cap (wallTerms rules refinement wall)) (compose (refinement.boundary lower)) :=
  .compose rules capRead (fun _ => .substitute _ _ wallRead) ((rules.checking.exact _ _).mpr (refinement.boundary lower))

/-- Independently checked refinements compute literally the same Russell code map. -/
theorem compiled_eq (leftRules : Rules scope leftArity) (rightRules : Rules scope rightArity)
    (left : FaceRefinement parent leftRules.faces) (right : FaceRefinement parent rightRules.faces)
    {cap : CodeTerm scope} {wall : CodeTerm (.dimension (.face scope parent))}
    {capCode : Map context Codes} {wallCode : Map (intervalProduct parent.context) Codes}
    (capRead : Elaborates registry cap capCode) (wallRead : Elaborates registry wall wallCode)
    (lower : (endpointSite parent.context false).thenMap wallCode = (forgetFace parent).thenMap capCode) :
    compose (left.boundary lower) = compose (right.boundary lower) :=
  (agreement leftRules rightRules left right (.refl cap) wall).code_eq
    (elaborates leftRules left capRead wallRead lower) (elaborates rightRules right capRead wallRead lower)

/-- The same accepted code and its chosen decoded formation are available from both source terms. -/
theorem common_reuse (leftRules : Rules scope leftArity) (rightRules : Rules scope rightArity)
    (left : FaceRefinement parent leftRules.faces) (right : FaceRefinement parent rightRules.faces)
    {cap : CodeTerm scope} {wall : CodeTerm (.dimension (.face scope parent))}
    {capCode : Map context Codes} {wallCode : Map (intervalProduct parent.context) Codes}
    (capRead : Elaborates registry cap capCode) (wallRead : Elaborates registry wall wallCode)
    (lower : (endpointSite parent.context false).thenMap wallCode = (forgetFace parent).thenMap capCode) :
    ∃ code : Map context Codes,
      (CodeTerm.compose leftRules cap (wallTerms leftRules left wall)).reuse registry =
        some ⟨code, DependentRussell.form code⟩ ∧
      (CodeTerm.compose rightRules cap (wallTerms rightRules right wall)).reuse registry =
        some ⟨code, DependentRussell.form code⟩ := by
  refine ⟨compose (left.boundary lower), CodeTerm.reuse_exact (elaborates leftRules left capRead wallRead lower), ?_⟩
  rw [compiled_eq leftRules rightRules left right capRead wallRead lower]
  exact CodeTerm.reuse_exact (elaborates rightRules right capRead wallRead lower)

namespace Example

open PresheafNat (terminal)

private abbrev signedScope := Telescope.dimension (.empty terminal)
private def dimensionName : Fin signedScope.dimensionCount := ⟨0, by decide⟩

private def endpointGuards (index : Fin 2) : Dimension signedScope.dimensionCount :=
  .literal dimensionName (index == 1)

/-- The finite checker certifies splitting the written boundary of a dimension into its endpoints. -/
theorem endpoint_refinement :
    FaceRefinement (Exterior.scoped signedScope
      (.join (.literal dimensionName false) (.literal dimensionName true))).face
      (fun i => Exterior.scoped signedScope (endpointGuards i)) :=
  of_guard_check signedScope _ endpointGuards (by decide +kernel)

end Example

end FaceRefinement

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.UniverseComposition
