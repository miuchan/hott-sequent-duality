import CubicalSignatureNativeMixedTelescopeExample
import CubicalSignatureNativeDependentSortDisplays
import CubicalSignatureNativeGuardedTerminal
import CubicalVertexLabelKernel

namespace NatCubical.Glue.Sections.SignatureNativeCompatibilityWeakEquivalenceObstruction

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open VertexLabelKernel (Vertex vertexSub pre evaluate evaluate_subst pre_congruent vertex_square)
open DependentVectors.RecursiveCircle (booleanVertexSub)
open SignatureNativeGuardedCellCorners (onePoint)
open SignatureNativePointedRoofs (unitFamily)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativeMixedTelescope (Guarded)
open SignatureNativePrefixExpressions (Shape Morphism indices totals external constructorValue weaken)
open SignatureNativePrefixArityLimits (product productProjection productLift pullback)
open SignatureNativePrefixExactExpressions (Generated)
open SignatureNativeDependentSortDisplays (ofDisplay identitySort toIdentity sigmaIso)
open SignatureNativeDependentSorts (matchingMap matchingTarget)
open SignatureNativeGuardedCellFilling (inclusion)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers)
open BrownMappingPaths (constant applyPaths)

noncomputable section

private def labels (B : Context.{0}) : Displayed.{1,0} B where
  fibre {d} _ := Vertex d → Bool
  restrict value sub vertex := value (pre sub vertex)
  identity _ := HEq.rfl
  compose value first next := heq_of_eq (funext fun vertex =>
    congrArg value (funext fun name => (evaluate_subst (first name) next vertex).symm))
  congruent := by
    intro d e parameter value first next same
    exact heq_of_eq (funext fun vertex => congrArg value (pre_congruent same vertex))

private theorem vertex_reads {d : Nat} (vertex : Vertex d) : pre (vertexSub vertex) Fin.elim0 = vertex := by
  funext name
  unfold pre
  cases h : vertex name <;> simp [booleanVertexSub, vertexSub, CubeSub.fromBasic, evaluate, h]

private def labelAt {B : Context.{0}} {d : Nat} {face : Extent d}
    (wall : Partial (labels B).total face) (vertex : Vertex d) : Bool := by
  classical
  exact if seen : face.holds (vertexSub vertex) then (wall.value (vertexSub vertex) seen).2 Fin.elim0 else false

/-- A table can extend a wall lift by assigning the unmatched closed
    vertices false. The assignment commutes with all cubical restrictions. -/
def tableUniform (B : Context.{0}) : UniformFillers (over := (labels B).projection) Cofibrations.original where
  lifts face _ base wall over := by
    refine ⟨⟨base, labelAt wall⟩, rfl, ?_⟩
    intro e sub active
    apply Sigma.ext (over sub active).symm
    apply heq_of_eq
    funext vertex
    let direct := vertexSub (pre sub vertex)
    let inside := vertexSub vertex
    have same := vertex_square sub vertex
    have inner := face.stable active inside
    have reads := (face.congruent same).mp inner
    change labelAt wall (pre sub vertex) = (wall.value sub active).2 vertex
    unfold labelAt
    rw [dite_eq_left reads]
    have restricted := congrArg (fun point : (labels B).total.At 0 => point.2 Fin.elim0)
      (wall.natural sub inside active inner)
    have chosen := congrArg (fun point : (labels B).total.At 0 => point.2 Fin.elim0)
      (wall.congruent same inner reads)
    change (wall.value sub active).2 (pre inside Fin.elim0) = _ at restricted
    exact chosen.symm.trans (restricted.symm.trans (congrArg (wall.value sub active).2 (vertex_reads vertex)))
  natural := by
    intro d e face allowed base wall over sub moved
    refine Sigma.ext rfl ?_
    apply heq_of_eq
    funext vertex
    let direct := vertexSub (pre sub vertex)
    let inside := sub.thenDo (vertexSub vertex)
    have same := vertex_square sub vertex
    change labelAt wall (pre sub vertex) = labelAt (wall.pull sub) vertex
    unfold labelAt
    by_cases visible : face.holds direct
    · have seen := (face.congruent same).mpr visible
      rw [dite_eq_left visible, dite_eq_left seen]
      exact congrArg (fun point : (labels B).total.At 0 => point.2 Fin.elim0)
        (wall.congruent same seen visible).symm
    · have missing := fun seen => visible ((face.congruent same).mp seen)
      rw [dite_eq_right visible, dite_eq_right missing]

private abbrev base : Context.{0} := onePoint.{1}
private abbrev index := unitFamily base
private abbrev table : Fibrant.{1,0} index.family.total := ⟨labels index.family.total, (tableUniform index.family.total).kan⟩

/-- A native sort with two globally distinct Boolean-labelled points. -/
def sourceSort : SignatureNativeDependentSorts.Model base := ofDisplay index table

/-- The terminal relative sort identifies all labels above its index. -/
def targetSort : SignatureNativeDependentSorts.Model base := identitySort index

private def collapseSort : SignatureNativeDependentSorts.Arrow sourceSort targetSort :=
  toIdentity index (FamilyMap.identityFamily index.family.projection)

private def collapseRetract : UniformFillers.ArrowRetract (matchingMap collapseSort) table.family.projection := by
  let geom := sigmaIso index table
  let matchTarget := matchingTarget collapseSort
  let project : Map matchTarget index.family.total := ⟨fun point => point.val.2, fun _ _ => rfl⟩
  let diagonal : Map index.family.total matchTarget := ⟨fun point => ⟨(point, point), rfl⟩, fun _ _ => rfl⟩
  exact {
    intoDomain := geom.backward
    backDomain := geom.forward
    intoBase := project
    backBase := diagonal
    intoSquare _ := rfl
    backSquare _ := rfl
    domainCancel := geom.forward_backward
    baseCancel point := Subtype.ext (Prod.ext point.property rfl) }

/-- The collapse of the source sort is the label-table projection,
    including the native relative matching presentation. -/
def collapseUniform : UniformFillers (over := matchingMap collapseSort) Cofibrations.original :=
  UniformFillers.retract collapseRetract (tableUniform index.family.total)

theorem collapseMarked : SignatureNativeDependentSorts.Marked collapseSort :=
  ⟨⟨UniformFillers.identity _ Cofibrations.original⟩, ⟨collapseUniform⟩⟩

/-- The explicit presheaf lifting test for all degreewise monomorphisms. -/
def LiftsAllMonos {A B : Context.{0}} (over : Map A B) : Prop :=
  ∀ {P Q : Context.{0}} (includeMap : Map P Q), (∀ d, Function.Injective (@includeMap.apply d)) →
    ∀ (specified : Map P A) (to : Map Q B), specified.thenMap over = includeMap.thenMap to →
      ∃ lift : Map Q A, includeMap.thenMap lift = specified ∧ lift.thenMap over = to

private def extendVertex {P Q : Context.{0}} (includeMap : Map P Q)
    (written : P.At 0 → Bool) (point : Q.At 0) : Bool := by
  classical
  exact if found : ∃ x, includeMap.apply x = point then written (Classical.choose found) else false

private theorem extendVertex_at {P Q : Context.{0}} (includeMap : Map P Q)
    (injects : Function.Injective (@includeMap.apply 0))
    (written : P.At 0 → Bool) (point : P.At 0) :
    extendVertex includeMap written (includeMap.apply point) = written point := by
  have found : ∃ x, includeMap.apply x = includeMap.apply point := ⟨point, rfl⟩
  unfold extendVertex
  rw [dite_eq_left found]
  exact congrArg written (injects (Classical.choose_spec found))

private def extendTable {B P Q : Context.{0}} (includeMap : Map P Q)
    (specified : Map P (labels B).total) (to : Map Q B) : Map Q (labels B).total where
  apply point := ⟨to.apply point, fun vertex =>
    extendVertex includeMap (fun sizeZero => (specified.apply sizeZero).2 Fin.elim0)
      (Q.restrict point (vertexSub vertex))⟩
  natural point sub := by
    apply Sigma.ext (to.natural point sub)
    apply heq_of_eq
    funext vertex
    have same : Q.restrict point (vertexSub (pre sub vertex)) =
        Q.restrict (Q.restrict point sub) (vertexSub vertex) :=
      (Q.congruent point (vertex_square sub vertex)).symm.trans (Q.compose point sub (vertexSub vertex)).symm
    exact congrArg (extendVertex includeMap (fun sizeZero => (specified.apply sizeZero).2 Fin.elim0)) same

/-- The table projection lifts against every mono, independently of
    a choice of a syntactically classified face. -/
theorem tableLiftsAllMonos (B : Context.{0}) : LiftsAllMonos (labels B).projection := by
  intro P Q includeMap injects specified to agrees
  refine ⟨extendTable includeMap specified to, ?_, rfl⟩
  apply Map.equal_of_apply_eq
  intro d point
  apply Sigma.ext (congrArg (fun (move : Map P B) => move.apply point) agrees).symm
  apply heq_of_eq
  funext vertex
  let original := P.restrict point (vertexSub vertex)
  let written : P.At 0 → Bool := fun sizeZero => (specified.apply sizeZero).2 Fin.elim0
  change extendVertex includeMap written (Q.restrict (includeMap.apply point) (vertexSub vertex)) =
    (specified.apply point).2 vertex
  have same : (specified.apply point).2 (pre (vertexSub vertex) Fin.elim0) = written original :=
    congrArg (fun (value : (labels B).total.At 0) => value.2 Fin.elim0)
      (specified.natural point (vertexSub vertex))
  exact (congrArg (extendVertex includeMap written) (includeMap.natural point (vertexSub vertex))).trans
    ((extendVertex_at includeMap (injects 0) written original).trans
      (same.symm.trans (congrArg (specified.apply point).2 (vertex_reads vertex))))

private theorem liftsRetract {A B C D : Context.{0}} {smaller : Map A B} {larger : Map C D}
    (change : UniformFillers.ArrowRetract smaller larger) (lifting : LiftsAllMonos larger) :
    LiftsAllMonos smaller := by
  intro P Q includeMap injects specified to agrees
  have posed : (specified.thenMap change.intoDomain).thenMap larger =
      includeMap.thenMap (to.thenMap change.intoBase) :=
    Map.equal_of_apply_eq fun point => (change.intoSquare (specified.apply point)).trans
      (congrArg change.intoBase.apply (congrArg (fun (move : Map P B) => move.apply point) agrees))
  obtain ⟨found, lower, upper⟩ :=
    lifting includeMap injects (specified.thenMap change.intoDomain) (to.thenMap change.intoBase) posed
  refine ⟨found.thenMap change.backDomain, ?_, ?_⟩
  · exact Map.equal_of_apply_eq fun point =>
      (congrArg change.backDomain.apply (congrArg (fun (move : Map P C) => move.apply point) lower)).trans
        (change.domainCancel (specified.apply point))
  · exact Map.equal_of_apply_eq fun point =>
      (change.backSquare (found.apply point)).trans
        ((congrArg change.backBase.apply (congrArg (fun (move : Map Q D) => move.apply point) upper)).trans
          (change.baseCancel (to.apply point)))

theorem matching_lifts_all_monos : LiftsAllMonos (matchingMap collapseSort) :=
  liftsRetract collapseRetract (tableLiftsAllMonos index.family.total)

/-- The original index leg is the identity and independently lifts every mono. -/
theorem index_lifts_all_monos : LiftsAllMonos collapseSort.index.value := by
  intro _ _ includeMap injects specified to agrees
  exact ⟨to, agrees.symm, rfl⟩

private abbrev old := Prefix.native base

private def tags : Context.{0} where
  At _ := ULift.{1} Bool
  restrict flag _ := flag
  identity _ := rfl
  compose _ _ _ := rfl
  congruent _ _ _ _ := rfl

private def part : Bool → Shape old.paths
  | false => indices old.paths
  | true => external old.paths tags

private def generatedPart : (tag : Bool) → Generated old.paths (part tag)
  | false => .index
  | true => .fixed tags

/-- A single guarded rule with an empty guard declares two points at
    each index, selecting one with a fixed external Boolean. -/
def declaration : Guarded old :=
  SignatureNativeMixedTelescopeExample.point
    (old.generated_supported (.products part generatedPart)) (productProjection part false)

private def namedTag (side : Bool) : Morphism (indices old.paths) (external old.paths tags) where
  map _ := ⟨fun _ => ⟨side⟩, fun _ _ => rfl⟩
  natural _ := rfl
  preserves _ := rfl

private def arguments (side : Bool) (tag : Bool) : Morphism (indices old.paths) (part tag) :=
  match tag with
  | false => Morphism.id (indices old.paths)
  | true => namedTag side

/-- Both endpoint expressions read the actual previous constructor.
    Their full motion laws come from constructor evaluation and product selection. -/
def endpoint (side : Bool) : Morphism (indices declaration.next.paths) (totals declaration.next.paths) :=
  (SignatureNativePrefixExpressions.weakenMap declaration.rule declaration.evaluation
    (productLift part (arguments side))).thenMap (constructorValue declaration.rule declaration.evaluation)

private def sourceValue : Map (declaration.rule.arity.space sourceSort) sourceSort.total.family.total where
  apply input := (sigmaIso index table).forward.apply ⟨input false, fun _ => (input true).down⟩
  natural input sub := (sigmaIso index table).forward.natural ⟨input false, fun _ => (input true).down⟩ sub

private def targetValue : Map (declaration.rule.arity.space targetSort) targetSort.total.family.total where
  apply input := input false
  natural _ _ := rfl

private theorem noWall (model : old.models.Obj) {d : Nat}
    (point : (SignatureNativeGuardedCellFilling.faceContext (declaration.rule.arity.face model)).At d) : False :=
  Extent.empty_elim point.property

def sourceModel : declaration.next.models.Obj where
  old := sourceSort
  value := sourceValue
  over := rfl
  onBoundary := Map.equal_of_apply_eq fun point => (noWall sourceSort point).elim

def targetModel : declaration.next.models.Obj where
  old := targetSort
  value := targetValue
  over := rfl
  onBoundary := Map.equal_of_apply_eq fun point => (noWall targetSort point).elim

def collapse : declaration.next.models.Hom sourceModel targetModel where
  old := collapseSort
  preserves := rfl

theorem collapse_marked : declaration.next.Marked collapse :=
  collapseMarked

/-- A literal compatibility condition can use two actual point
    expressions of the guarded prefix as its two legs. -/
def compatibility : Shape declaration.next.paths :=
  pullback (endpoint false) (endpoint true)

def generated : Generated declaration.next.paths compatibility :=
  .compatible (endpoint false) (endpoint true) .index .index .total

theorem source_empty {d : Nat} (point : (compatibility.space sourceModel).At d) : False := by
  have mismatch := congrArg (fun (item : sourceSort.total.family.total.At d) => item.2.2 (fun _ => false)) point.property
  change true = false at mismatch
  cases mismatch

/-- Both endpoint expressions become exactly equal after the marked collapse. -/
def target_inhabited (d : Nat) : (compatibility.space targetModel).At d :=
  ⟨(⟨PUnit.unit, PUnit.unit⟩, ⟨PUnit.unit, PUnit.unit⟩), rfl⟩

theorem change_not_surjective :
    ¬ ∃ source : (compatibility.space sourceModel).At 0,
      (compatibility.change collapse).apply source = target_inhabited 0 := by
  rintro ⟨source, _⟩
  exact source_empty source

theorem change_not_uniform :
    ¬ Nonempty (UniformFillers (over := compatibility.change collapse) Cofibrations.original) := by
  rintro ⟨uniform⟩
  let boundary : Partial (compatibility.space sourceModel) (Extent.empty 0) :=
    { value := fun _ shown => (Extent.empty_elim shown).elim
      natural _ _ shown _ := (Extent.empty_elim shown).elim
      congruent _ shown _ := (Extent.empty_elim shown).elim }
  let lift := uniform.lifts (Extent.empty 0) (Extent.empty_allowed 0) (target_inhabited 0)
    boundary (fun _ shown => (Extent.empty_elim shown).elim)
  exact source_empty lift.value

/-- Both actual tests of the strict guarded collapse lift arbitrary
    degreewise monomorphisms. In the test model both are trivial fibrations. -/
theorem collapse_lifts_all_monos :
    LiftsAllMonos collapse.old.index.value ∧ LiftsAllMonos (matchingMap collapse.old) :=
  ⟨index_lifts_all_monos, matching_lifts_all_monos⟩

private def emptyContext : Context.{0} where
  At _ := PEmpty
  restrict value _ := value.elim
  identity value := value.elim
  compose value _ _ := value.elim
  congruent value _ _ _ := value.elim

theorem change_does_not_lift_all_monos : ¬ LiftsAllMonos (compatibility.change collapse) := by
  intro projected
  let includeMap : Map emptyContext onePoint.{1} := ⟨fun point => point.elim, fun point _ => point.elim⟩
  let chosen : Map onePoint.{1} (compatibility.space targetModel) :=
    ⟨fun {d} _ => target_inhabited d, fun _ _ => rfl⟩
  let nothing : Map emptyContext (compatibility.space sourceModel) :=
    ⟨fun point => point.elim, fun point _ => point.elim⟩
  obtain ⟨lift, _, _⟩ := projected includeMap (fun _ point => point.elim) nothing chosen
    (Map.equal_of_apply_eq fun point => point.elim)
  exact source_empty (lift.apply PUnit.unit (d := 0))

end
end NatCubical.Glue.Sections.SignatureNativeCompatibilityWeakEquivalenceObstruction
