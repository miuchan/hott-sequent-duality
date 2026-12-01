import CubicalRawOrdinaryReduction

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma

open BoundSides (CubeSub)
open FormationCompiler (Comparison)
open DependentPaths (endpointSite genericSite generic_endpoint)
open MixedSubstitution (TermField)
open NeutralSpines (DimensionCode)

namespace WrittenComposition

variable {context : Presheaf.{0}} {scope : Telescope context count} {arity : Nat}
variable (written : WrittenComposition scope arity)

abbrev Full (index : Fin arity) : Prop :=
  ∀ {d} (site : context.At d), (written.faces index).face.holds site

theorem full_of_forced (index : Fin arity)
    (forced : (Extent.formula (written.guard index)).holds CubeSub.identity) : written.Full index := by
  intro d site
  change (DimensionCode.ofExpression ((written.guard index).subst (scope.dimensionSub site))).val.erase.eval
    ([].contains : CCHMGeometry.Literal → Bool) = true
  have active := (Extent.formula (written.guard index)).stable forced (scope.dimensionSub site)
  rw [cube_left_identity, Extent.formula_holds] at active
  rw [DimensionCode.ofExpression_eval]
  exact active

/-- Project the actual whole side at the upper endpoint when its
exterior face contains every site of the ambient context. -/
def upperField (index : Fin arity) (full : written.Full index)
    (side : Section (written.sideType index)) : TermField written.ambient (endpointSite context true) where
  member :=
    { apply := fun site => written.ambient.family.total.restrict
        (DependentKan.sideLine (written.faces index) side ⟨site, full site⟩) (CubeSub.close true)
      natural := fun site sub => by
        rw [written.ambient.family.total.compose, ← CubeSub.lift_close, ← written.ambient.family.total.compose]
        exact congrArg (fun value => written.ambient.family.total.restrict value (CubeSub.close true))
          (DependentKan.sideLine_restrict (written.faces index) side ⟨site, full site⟩ sub) }
  indexed site :=
    ((written.ambient.family.projection.natural _ _).symm.trans
      (congrArg (fun value => (Russell.UATransport.intervalProduct context).restrict value (CubeSub.close true))
        (DependentKan.sideLine_parameter (written.faces index) side ⟨site, full site⟩))).trans
        (generic_endpoint context site true)

def upperWall (index : Fin arity) (full : written.Full index) (side : Section (written.sideType index)) :
    Section written.resultType :=
  Section.recover (Comparison.canonical written.ambient (endpointSite context true))
    (written.upperField index full side)

theorem compose_full_wall {cap : Section written.capType}
    {sides : (index : Fin arity) → Section (written.sideType index)}
    (valid : DependentKan.Valid written.faces cap sides) (index : Fin arity) (full : written.Full index) :
    DependentKan.compose valid = written.upperWall index full (sides index) := by
  have fields : (DependentKan.compose valid).member = (written.upperWall index full (sides index)).member := by
    apply Section.recover_unique (Comparison.canonical written.ambient (endpointSite context true))
    intro d site
    have h := DependentKan.compose_on_row valid site (CubeSub.identity : CubeSub d d)
      index (full (context.restrict site CubeSub.identity))
    rw [written.ambient.family.total.identity] at h
    have same : (⟨context.restrict site CubeSub.identity, full (context.restrict site CubeSub.identity)⟩ :
        (written.faces index).face.context.At d) = ⟨site, full site⟩ :=
      Subtype.ext (context.identity site)
    rw [same] at h
    exact h
  generalize DependentKan.compose valid = left at *
  generalize written.upperWall index full (sides index) = right at *
  cases left
  cases right
  cases fields
  rfl

end WrittenComposition

namespace Raw

/-- The head rule selects a written wall and reads its checked whole
section. The reduct uses the ambient typing at that wall's upper end. -/
inductive FullKanRootStep (registry : Conversions) : {context : Presheaf.{0}} → {count : Nat} →
    {scope : Telescope context count} → Raw scope → Raw scope → Prop
  | select {context : Presheaf.{0}} {scope : Telescope context count} {arity : Nat}
      (written : WrittenComposition scope arity) (cap : Raw scope)
      (walls : (i : Fin arity) → Raw (written.sideScope i)) (index : Fin arity) (full : written.Full index)
      (actual : SelectedArgument registry (written.sideFormation index) (walls index)) :
      FullKanRootStep registry (.compose written cap walls)
        (.given written.resultFormation (written.upperWall index full actual.checked.member))

theorem FullKanRootStep.preserve {context : Presheaf.{0}} {scope : Telescope context count} {registry : Conversions}
    {first next : Raw scope} (step : FullKanRootStep registry first next) {input : Typed scope}
    (checked : Elaborates registry first input) :
    ∃ output, Elaborates registry next output ∧ input.inferredMember = output.inferredMember := by
  cases step with
  | select written cap walls index full actual =>
    cases checked with
    | compose _ _ sides _ fits boundary =>
      have selected := actual.exact (sides index) (fits index)
      have same := written.compose_full_wall ((written.boundary.exact _ _).mp boundary) index full
      rw [selected] at same
      exact ⟨_, .given _ _, congrArg
        (fun value => (Typed.given (scope := scope) written.resultFormation value).inferredMember) same⟩

private def asLeaf {context : Presheaf.{0}} {scope : Telescope context count}
    (checked : InferredMember context) : Raw scope := .given checked.formation checked.member

theorem FullKanRootStep.target {context : Presheaf.{0}} {scope : Telescope context count} {registry : Conversions}
    {first next : Raw scope} (step : FullKanRootStep registry first next) {input : Typed scope}
    (checked : Elaborates registry first input) : next = asLeaf input.inferredMember := by
  cases step with
  | select written cap walls index full actual =>
    obtain ⟨_, elaborated, same⟩ := (FullKanRootStep.select written cap walls index full actual).preserve checked
    cases elaborated
    exact congrArg asLeaf same.symm

theorem FullKanRootStep.unique_target {context : Presheaf.{0}} {scope : Telescope context count}
    {registry : Conversions} {source left right : Raw scope}
    (first : FullKanRootStep registry source left) (next : FullKanRootStep registry source right)
    {input : Typed scope} (checked : Elaborates registry source input) : left = right :=
  (first.target checked).trans (next.target checked).symm

theorem FullKanRootStep.exists_at {context : Presheaf.{0}} {scope : Telescope context count}
    {registry : Conversions} {arity : Nat} {written : WrittenComposition scope arity}
    {cap : Raw scope} {walls : (i : Fin arity) → Raw (written.sideScope i)} {input : Typed scope}
    (checked : Elaborates registry (.compose written cap walls) input)
    (index : Fin arity) (full : written.Full index) :
    ∃ next, FullKanRootStep registry (.compose written cap walls) next := by
  cases checked with
  | compose _ _ sides _ fits _ =>
    exact ⟨_, .select written cap walls index full ⟨_, _, sides index, fits index⟩⟩

/-- After a checked change in the cap or any of the whole walls, the
same full-face contraction reaches the original raw reduct. -/
theorem FullKanRootStep.replay_box {context : Presheaf.{0}} {scope : Telescope context count}
    {registry : Conversions} {arity : Nat} {written : WrittenComposition scope arity}
    {cap newCap target : Raw scope} {walls newWalls : (i : Fin arity) → Raw (written.sideScope i)}
    {first next : Typed scope} (head : FullKanRootStep registry (.compose written cap walls) target)
    (old : Elaborates registry (.compose written cap walls) first)
    (replacement : Elaborates registry (.compose written newCap newWalls) next)
    (same : first.inferredMember = next.inferredMember) :
    FullKanRootStep registry (.compose written newCap newWalls) target := by
  have original := head.target old
  cases head with
  | select _ _ _ index full _ =>
    obtain ⟨result, move⟩ := FullKanRootStep.exists_at replacement index full
    have exact := (move.target replacement).trans ((congrArg asLeaf same).symm.trans original.symm)
    exact exact ▸ move

end Raw

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma
