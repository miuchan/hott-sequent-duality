import SyntacticCwFHammockDistinguishedCharts

namespace SyntacticCwF.Hammock.DistinguishedColumn

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Inverse)
open NatCubical.Glue.Sections.SignatureSimplicialRealization (Simplicial Realization)
open IdentitySubsets (Layout Padding preserveAll)

universe u v w

/-- Insert one literal backward identity between the two original signed words. -/
def oneBackward (before after : List Direction) : Layout :=
  preserveAll before ++ (.backward, true) :: preserveAll after

private theorem preserveAll_signs (signs : List Direction) : (preserveAll signs).signs = signs := by
  induction signs with
  | nil => rfl
  | cons sign signs ih => exact congrArg (List.cons sign) ih

private theorem preserveAll_retained (signs : List Direction) : (preserveAll signs).retained = signs := by
  induction signs with
  | nil => rfl
  | cons sign signs ih => exact congrArg (List.cons sign) ih

theorem oneBackward_signs (before after : List Direction) :
    (oneBackward before after).signs = before ++ .backward :: after := by
  induction before with
  | nil => exact congrArg (List.cons .backward) (preserveAll_signs after)
  | cons sign before ih => exact congrArg (List.cons sign) ih

theorem oneBackward_retained (before after : List Direction) : (oneBackward before after).retained = before ++ after := by
  induction before with
  | nil => exact preserveAll_retained after
  | cons sign before ih => exact congrArg (List.cons sign) ih

private theorem backwardSlots_retained_insertion (before after : List Direction) :
    (Layout.backwardSlots (before ++ .backward :: after)).retained = (Layout.backwardSlots (before ++ after)).retained := by
  induction before with
  | nil => rfl
  | cons sign before ih =>
    cases sign with
    | forward => exact congrArg (List.cons .forward) ih
    | backward => exact ih

private theorem preserveAll_word {C : SortCategory.{u,u}} {M : Marking C} (signs : List Direction) :
    ∀ {X Y : C.Obj} {small whole : Word M X Y}, Padding (preserveAll signs) small whole → small = whole := by
  induction signs with
  | nil =>
    intro _ _ _ _ reads
    cases reads
    rfl
  | cons sign signs ih =>
    intro _ _ _ _ reads
    change Padding ((sign, false) :: preserveAll signs) _ _ at reads
    cases reads with
    | keep _ arrow tail => exact congrArg (Word.cons sign arrow) (ih tail)

/-- The two actual padding operations give exactly the simultaneous padding
of all backward slots, preserving all intervening original arrows. -/
theorem composeBackwardPadding {C : SortCategory.{u,u}} {M : Marking C} (before after : List Direction) :
    ∀ {X Y : C.Obj} {small middle whole : Word M X Y},
      Padding (Layout.backwardSlots (before ++ after)) small middle →
      Padding (oneBackward before after) middle whole →
      Padding (Layout.backwardSlots (before ++ .backward :: after)) small whole := by
  induction before with
  | nil =>
    intro _ _ _ _ _ first last
    change Padding ((.backward, true) :: preserveAll after) _ _ at last
    cases last with
    | unit _ body => exact .unit .backward ((preserveAll_word after body) ▸ first)
  | cons sign before ih =>
    intro _ _ _ _ _ first last
    change Padding ((sign, false) :: oneBackward before after) _ _ at last
    cases sign with
    | forward =>
      change Padding ((.forward, false) :: Layout.backwardSlots (before ++ after)) _ _ at first
      cases last with
      | keep _ arrow body =>
        cases first with
        | keep _ _ prior => exact .keep .forward arrow (ih prior body)
    | backward =>
      change Padding ((.backward, true) :: Layout.backwardSlots (before ++ after)) _ _ at first
      cases first with
      | unit _ prior =>
        cases last with
        | keep _ _ body => exact .unit .backward (ih prior body)

variable {C : SortCategory.{u,u}} (M : Marking C) (X Y : C.Obj)

noncomputable def insertBackward (before after : List Direction) :
    Simplicial.Map (chart M X Y (before ++ after)) (chart M X Y (before ++ .backward :: after)) :=
  ((renameChart M X Y (oneBackward_retained before after).symm).thenMap (pad M X Y (oneBackward before after))).thenMap
    (renameChart M X Y (oneBackward_signs before after))

theorem insertBackward_reads (before after : List Direction) {n : Nat}
    (point : (chart M X Y (before ++ after)).grade n) :
    Padding (oneBackward before after) point.val.2 ((insertBackward M X Y before after).apply point).val.2 :=
  padWord_reads M X Y ((renameChart M X Y (oneBackward_retained before after).symm).apply point)

/-- The assembly inserts a backward identity without changing the protected
head or any earlier inserted identities. -/
theorem fillBackward_insertion (before after : List Direction) :
    fillBackward M X Y (before ++ .backward :: after) =
      ((renameChart M X Y (backwardSlots_retained_insertion before after)).thenMap
        (fillBackward M X Y (before ++ after))).thenMap (insertBackward M X Y before after) := by
  apply Simplicial.Map.ext
  intro n point
  let read := (renameChart M X Y (backwardSlots_retained_insertion before after)).apply point
  let prior := (fillBackward M X Y (before ++ after)).apply read
  have composed := composeBackwardPadding before after (fillBackward_reads M X Y (before ++ after) read)
    (insertBackward_reads M X Y before after prior)
  exact Subtype.ext (congrArg (Sigma.mk point.val.1)
    ((fillBackward_reads M X Y (before ++ .backward :: after) point).unique_whole composed))

private theorem backwardSlots_forwardOnly (signs : List Direction) (absent : .backward ∉ signs) :
    Layout.backwardSlots signs = preserveAll signs := by
  induction signs with
  | nil => rfl
  | cons sign signs ih =>
    cases sign with
    | backward => exact (absent List.mem_cons_self).elim
    | forward => exact congrArg (List.cons (.forward, false)) (ih (fun has => absent (List.mem_cons_of_mem _ has)))

private noncomputable def splitLastBackward (signs : List Direction) (has : .backward ∈ signs) :
    Σ before : List Direction, {after : List Direction // signs = before ++ .backward :: after ∧ .backward ∉ after} := by
  induction signs with
  | nil => contradiction
  | cons sign rest ih =>
    by_cases later : .backward ∈ rest
    · obtain ⟨before, after, reads, absent⟩ := ih later
      exact ⟨sign :: before, after, congrArg (List.cons sign) reads, absent⟩
    · have atHead := (List.mem_cons.mp has).resolve_right later
      cases atHead
      exact ⟨[], rest, rfl, later⟩

private noncomputable def splitFirstBackward (signs : List Direction) (has : .backward ∈ signs) :
    Σ before : List Direction, {after : List Direction // signs = before ++ .backward :: after ∧ .backward ∉ before} := by
  induction signs with
  | nil => contradiction
  | cons sign rest ih =>
    cases sign with
    | backward => exact ⟨[], rest, rfl, List.not_mem_nil⟩
    | forward =>
      have inRest := (List.mem_cons.mp has).resolve_left (by decide)
      obtain ⟨before, after, reads, absent⟩ := ih inRest
      exact ⟨.forward :: before, after, congrArg (List.cons .forward) reads,
        fun inside => absent ((List.mem_cons.mp inside).resolve_left (by decide))⟩

theorem forwardOnly_eq_replicate (signs : List Direction) (absent : .backward ∉ signs) :
    signs = List.replicate signs.length .forward := by
  induction signs with
  | nil => rfl
  | cons sign signs ih =>
    cases sign with
    | backward => exact (absent List.mem_cons_self).elim
    | forward => exact congrArg (List.cons .forward) (ih (fun has => absent (List.mem_cons_of_mem _ has)))

variable {T : SortCategory.{v,w}} (eval : Realization.{u,v,w} T)

noncomputable def realizedFillBackwardForwardOnly (signs : List Direction) (absent : .backward ∉ signs) :
    Inverse (eval.functor.map (fillBackward M X Y signs)) := by
  have layout := backwardSlots_forwardOnly signs absent
  have retained : (Layout.backwardSlots signs).retained = signs :=
    (congrArg Layout.retained layout).trans (preserveAll_retained signs)
  have reads : fillBackward M X Y signs = renameChart M X Y retained := by
    apply Simplicial.Map.ext
    intro n point
    have padded := (congrArg (fun mask => Padding mask point.val.2 ((fillBackward M X Y signs).apply point).val.2)
      layout) ▸ fillBackward_reads M X Y signs point
    exact Subtype.ext (congrArg (Sigma.mk point.val.1) (preserveAll_word signs padded).symm)
  exact (congrArg eval.functor.map reads).symm ▸ eval.strictInverse (renameChart M X Y retained)
    (renameChart M X Y retained.symm) rfl rfl

private noncomputable def realizedFillBackwardBySlot {admitted : List Direction → List Direction → Prop}
    (one : ∀ before after, admitted before after → Inverse (eval.functor.map (insertBackward M X Y before after)))
    (select : ∀ signs : List Direction, .backward ∈ signs → Σ before : List Direction,
      {after : List Direction // signs = before ++ .backward :: after ∧ admitted before after})
    (signs : List Direction) : Inverse (eval.functor.map (fillBackward M X Y signs)) := by
  by_cases has : .backward ∈ signs
  · obtain ⟨before, after, reads, permitted⟩ := select signs has
    have shorter : (before ++ after).length < signs.length := by rw [reads]; simp
    subst signs
    let retained := backwardSlots_retained_insertion before after
    have rename := eval.strictInverse (renameChart M X Y retained) (renameChart M X Y retained.symm) rfl rfl
    have prior := realizedFillBackwardBySlot one select (before ++ after)
    exact (congrArg eval.functor.map (fillBackward_insertion M X Y before after)).symm ▸
      eval.composed (eval.composed rename prior) (one before after permitted)
  · exact realizedFillBackwardForwardOnly M X Y eval signs has
termination_by signs.length

/-- Insert the backward identities from left to right, using inversion of
one slot whose old suffix contains only forward arrows. -/
noncomputable def realizedFillBackwardOfRightmost
    (one : ∀ before after, .backward ∉ after → Inverse (eval.functor.map (insertBackward M X Y before after)))
    (signs : List Direction) : Inverse (eval.functor.map (fillBackward M X Y signs)) :=
  realizedFillBackwardBySlot M X Y eval one splitLastBackward signs

/-- Insert the backward identities from right to left, using inversion of
one slot whose old prefix contains only forward arrows. -/
noncomputable def realizedFillBackwardOfLeftmost
    (one : ∀ before after, .backward ∉ before → Inverse (eval.functor.map (insertBackward M X Y before after)))
    (signs : List Direction) : Inverse (eval.functor.map (fillBackward M X Y signs)) :=
  realizedFillBackwardBySlot M X Y eval one splitFirstBackward signs

end SyntacticCwF.Hammock.DistinguishedColumn
