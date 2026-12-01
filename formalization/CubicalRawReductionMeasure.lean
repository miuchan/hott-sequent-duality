import CubicalRawOrdinaryReduction
import CubicalRawGlueReduction

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.Raw

private def tableSize : {n : Nat} → (Fin n → Nat) → Nat
  | 0, _ => 0
  | _+1, sizes => sizes 0 + tableSize (fun index => sizes index.succ)

private theorem tableSize_lt_at {n : Nat} {before after : Fin n → Nat} (row : Fin n)
    (smaller : after row < before row) (others : ∀ i, i ≠ row → before i = after i) :
    tableSize after < tableSize before := by
  induction n with
  | zero => exact row.elim0
  | succ n ih =>
    cases row using Fin.cases with
    | zero =>
      have tail : (fun i : Fin n => before i.succ) = fun i => after i.succ :=
        funext fun i => others i.succ (Fin.succ_ne_zero i)
      simp only [tableSize, tail, Nat.add_lt_add_iff_right]
      exact smaller
    | succ row =>
      have head := others 0 (Ne.symm (Fin.succ_ne_zero row))
      have tail := ih (before := fun i => before i.succ) (after := fun i => after i.succ) row smaller
        (fun i different => others i.succ (fun same => different (Fin.succ_inj.mp same)))
      simp only [tableSize, head, Nat.add_lt_add_iff_left]
      exact tail

/-- Count every written term constructor, including the cap and each
whole wall under its own scopes. Formed type and substitution data
are carried by the syntax and contain no recursively reducible raw terms. -/
def reductionSize : {context : Presheaf.{0}} → {count : Nat} → {scope : Telescope context count} →
    Raw scope → Nat
  | _, _, _, .given _ _ | _, _, _, .variable _ _ => 1
  | _, _, _, .lambda _ body => body.reductionSize + 1
  | _, _, _, .apply _ _ fn arg => fn.reductionSize + arg.reductionSize + 1
  | _, _, _, .pair _ _ left right => left.reductionSize + right.reductionSize + 1
  | _, _, _, .first _ _ term | _, _, _, .second _ _ term => term.reductionSize + 1
  | _, _, _, .substitute _ _ body => body.reductionSize + 1
  | _, _, _, .ascribe _ member => member.reductionSize + 1
  | _, _, _, .pathAbstract body => body.reductionSize + 1
  | _, _, _, .pathAbstractAt _ lower upper body =>
    lower.reductionSize + upper.reductionSize + body.reductionSize + 1
  | _, _, _, .pathApply path _ => path.reductionSize + 1
  | _, _, _, .glue _ _ base part => base.reductionSize + part.reductionSize + 1
  | _, _, _, .unglue term => term.reductionSize + 1
  | _, _, _, .ascribeRussell _ _ code value => code.reductionSize + value.reductionSize + 1
  | _, _, _, .compose _ cap walls => cap.reductionSize + tableSize (fun i => (walls i).reductionSize) + 1

theorem reductionSize_pos {context : Presheaf.{0}} {scope : Telescope context count} (term : Raw scope) :
    0 < term.reductionSize := by
  cases term <;> simp only [reductionSize] <;> omega

theorem PathRootStep.decreases {context : Presheaf.{0}} {scope : Telescope context count}
    {first next : Raw scope} (move : PathRootStep first next) : next.reductionSize < first.reductionSize := by
  cases move with
  | inferredBeta body position =>
    simp only [instantiateDimension, reductionSize]
    omega
  | declaredBeta _ lower upper body position =>
    have positive := reductionSize_pos lower
    simp only [instantiateDimension, reductionSize]
    omega
  | signedEndpoint _ lower upper body position side selects =>
    cases side <;> simp only [declaredEndpoint, reductionSize] <;> omega

theorem OrdinaryRootStep.decreases {context : Presheaf.{0}} {scope : Telescope context count}
    {first next : Raw scope} {registry : Conversions} (move : OrdinaryRootStep registry first next) :
    next.reductionSize < first.reductionSize := by
  cases move <;> simp only [instantiateTerm, reductionSize] <;> omega

theorem GlueRootStep.decreases {context : Presheaf.{0}} {scope : Telescope context count}
    {first next : Raw scope} (move : GlueRootStep first next) : next.reductionSize < first.reductionSize := by
  cases move <;> simp only [reductionSize] <;> omega

theorem RussellRootStep.decreases {context : Presheaf.{0}} {scope : Telescope context count}
    {first next : Raw scope} (move : RussellRootStep first next) : next.reductionSize < first.reductionSize := by
  cases move with
  | projectedCode _ _ witness _ =>
    have positive := reductionSize_pos witness
    simp only [reductionSize]
    omega

theorem RussellCodeCut.decreases {context : Presheaf.{0}} {scope : Telescope context count}
    {first next : Raw scope} {registry : Conversions} (move : RussellCodeCut registry first next) :
    next.reductionSize < first.reductionSize := by
  cases move with
  | selected _ _ witness _ _ _ =>
    have positive := reductionSize_pos witness
    simp only [reductionSize]
    omega

def RootDecreasing (rule : RootRule) : Prop :=
  ∀ {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count} {first next : Raw scope},
    rule.moves first next → next.reductionSize < first.reductionSize

theorem ContextStep.decreases {context : Presheaf.{0}} {scope : Telescope context count}
    {first next : Raw scope} {rule : RootRule} (move : ContextStep rule first next)
    (rootDecreases : RootDecreasing rule) : next.reductionSize < first.reductionSize := by
  induction move with
  | root move => exact rootDecreases move
  | composeWall written cap row move others ih =>
    have tableDecreases := tableSize_lt_at row ih
      (fun i different => congrArg reductionSize (others i different))
    simp only [reductionSize]
    omega
  | _ =>
    simp only [reductionSize]
    omega

theorem ContextStep.stronglyNormalizing {context : Presheaf.{0}} {scope : Telescope context count}
    {rule : RootRule} (rootDecreases : RootDecreasing rule) :
    WellFounded (fun next first : Raw scope => ContextStep rule first next) :=
  Subrelation.wf (fun move => move.decreases rootDecreases)
    (measure (reductionSize : Raw scope → Nat)).wf

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.Raw
