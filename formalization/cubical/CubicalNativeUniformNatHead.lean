import CubicalNativeUnifiedNatCutHeads

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.UniformNatHead

open Scoped (Read)
open NatCutHeads (Selection RecursorCut value_ext)
open WrittenNat (Recognizer checkNat)

variable {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n}

theorem number_restrict (input : Read scope) {d e : Nat} (site : c.At d) (change : BoundSides.CubeSub d e) :
    input.number (c.restrict site change) = input.number site :=
  (congrArg (fun value : (natural c).family.total.At e => (value.2 : Nat))
    (input.value.member.natural site change)).symm

/-- The predecessor is taken in each actual Nat fibre. Naturality of
    the checked numeral section gives naturality of this new section. -/
def predecessor (input : Read scope) : Read scope :=
  let member : Section (natural c) := ⟨
    ⟨fun site => ⟨site, (input.number site).pred⟩,
      fun site change => Sigma.ext rfl (heq_of_eq (congrArg Nat.pred (number_restrict input site change).symm))⟩,
    fun _ => rfl⟩
  ⟨member, .supplied (naturalForm c) member⟩

theorem predecessor_number (input : Read scope) (site : c.At d) :
    (predecessor input).number site = (input.number site).pred := rfl

/-- Test a numeral predicate on all generalized generators of the
    actual final context. The numeral stays fixed under restriction. -/
def test (generators : FiniteGenerators c) (input : Read scope) (predicate : Nat → Bool) : Bool :=
  generators.sites.all fun site => predicate (input.number site.2)

theorem test_exact (generators : FiniteGenerators c) (input : Read scope) (predicate : Nat → Bool) :
    test generators input predicate = true ↔ ∀ {d : Nat} (site : c.At d), predicate (input.number site) = true := by
  constructor
  · intro passed d site
    obtain ⟨generator, listed, change, covers⟩ := generators.covers site
    rw [← covers, number_restrict]
    exact List.all_eq_true.mp passed generator listed
  · intro passed
    exact List.all_eq_true.mpr fun site _ => passed site.2

inductive Decision (input : Read scope) where
  | zero (reads : input.value = (Read.zero scope).value)
  | successor (pred : Read scope) (reads : input.value = pred.successor.value)
  | mixed (zeroSite : ∃ (d : Nat) (site : c.At d), input.number site = 0)
      (succSite : ∃ (d : Nat) (site : c.At d), 0 < input.number site)

def Decision.selection {input : Read scope} : Decision input → Selection scope
  | .zero _ => .zero
  | .successor pred _ => .successor pred
  | .mixed _ _ => .pending input

theorem Decision.reads {input : Read scope} (decision : Decision input) : input.value = decision.selection.read.value := by
  cases decision with
  | zero same => exact same
  | successor pred same => exact same
  | mixed => rfl

/-- Determine whether the moved section is uniformly zero or uniformly
    a successor. The mixed case retains actual zero and positive sites. -/
def decideHead (generators : FiniteGenerators c) (input : Read scope) : Decision input :=
  if allZero : test generators input (fun value => value == 0) = true then
    .zero (value_ext _ _ fun site => beq_iff_eq.mp ((test_exact generators input _).mp allZero site))
  else if allPositive : test generators input (fun value => decide (0 < value)) = true then
    .successor (predecessor input) (value_ext _ _ fun site => by
      have positive := of_decide_eq_true ((test_exact generators input _).mp allPositive site)
      exact (Nat.succ_pred_eq_of_pos positive).symm)
  else .mixed
    (by
      obtain ⟨site, _, failed⟩ := List.all_eq_false.mp (Bool.eq_false_iff.mpr allPositive)
      exact ⟨site.1, site.2, Nat.eq_zero_of_not_pos (fun positive => failed (decide_eq_true positive))⟩)
    (by
      obtain ⟨site, _, failed⟩ := List.all_eq_false.mp (Bool.eq_false_iff.mpr allZero)
      exact ⟨site.1, site.2, Nat.pos_of_ne_zero (fun zero => failed (beq_iff_eq.mpr zero))⟩)

private theorem number_eq {first next : Read scope} (same : first.value = next.value)
    (site : c.At d) : first.number site = next.number site :=
  congrArg (fun member : Section (natural c) => (member.member.apply site).2) same

/-- The selector covers exactly the two uniform constructor cases,
    independently of whether the original syntax displayed a numeral. -/
def ConstructorCase (input : Read scope) : Prop :=
  input.value = (Read.zero scope).value ∨ ∃ pred : Read scope, input.value = pred.successor.value

theorem Decision.active_exact {input : Read scope} (decision : Decision input) :
    decision.selection.active = true ↔ ConstructorCase input := by
  cases decision with
  | zero same => exact ⟨fun _ => .inl same, fun _ => rfl⟩
  | successor pred same => exact ⟨fun _ => .inr ⟨pred, same⟩, fun _ => rfl⟩
  | mixed zeroSite succSite =>
    constructor
    · intro impossible
      cases impossible
    · rintro (zero | ⟨pred, successor⟩)
      · obtain ⟨d, site, positive⟩ := succSite
        rw [number_eq zero site] at positive
        exact (Nat.lt_irrefl 0 positive).elim
      · obtain ⟨d, site, vanishes⟩ := zeroSite
        rw [number_eq successor site] at vanishes
        exact (Nat.succ_ne_zero _ vanishes).elim

open Lexical (SubstitutionContext)

variable {ctx : SubstitutionContext} {host : Host} {recognizer : Recognizer}

/-- Feed the selected original dependent method through the exact
    reconstruction of the full written cut stack. -/
def rankedReduct (plan : RecursorCut host recognizer ctx) (generators : FiniteGenerators ctx.new) :
    Option {next : NativeCutProof ctx.target // NatCutHeads.Root plan.compiled next} :=
  let chosen := decideHead generators plan.moved
  plan.rankedReduct chosen.selection chosen.reads

theorem rankedReduct_exact (plan : RecursorCut host recognizer ctx) (generators : FiniteGenerators ctx.new) :
    (rankedReduct plan generators).isSome = true ↔ ConstructorCase plan.moved := by
  let chosen := decideHead generators plan.moved
  change (plan.rankedReduct chosen.selection chosen.reads).isSome = true ↔ _
  rw [plan.rankedReduct_available]
  exact chosen.active_exact

private def sourceSelection (plan : RecursorCut host recognizer ctx)
    (head : NatCutHeads.Head host recognizer ctx.sourceDecls plan.operand) :
    {selection : Selection ctx.target // plan.moved.value = selection.read.value} := by
  let choice := NatCutHeads.select ctx.target ctx.geometry.code 0 head
  have accepted := (run_iff host recognizer _ _ _).mpr plan.recursor.inputAt
  have same := Option.some.inj (accepted.symm.trans head.reads)
  have recognised : checkNat recognizer head.reading = some plan.recursor.natMember := by
    rw [← same]
    exact plan.recursor.recognized
  have whole := head.recognized_value recognised
  refine ⟨choice, value_ext _ _ fun site => ?_⟩
  exact (plan.recursor.natMember.pull_number ctx.target ctx.geometry.code site).trans
    ((number_eq whole (ctx.geometry.map.apply site)).trans
      ((NatCutHeads.select_number ctx.target ctx.geometry.code 0 head site).trans (Nat.add_zero _)).symm)

/-- A checked constructor spelling is stable under arbitrary mixed substitution.
    The real argument reading, rather than its untyped name, determines the
    predecessor and chosen dependent method. -/
noncomputable def rankedFromSource (plan : RecursorCut host recognizer ctx) :
    Option {next : NativeCutProof ctx.target // NatCutHeads.Root plan.compiled next} :=
  (NatCutHeads.Head.detect host recognizer ctx.sourceDecls plan.operand).bind fun head =>
    let chosen := sourceSelection plan head
    plan.rankedReduct chosen.val chosen.property

theorem rankedFromSource_available (plan : RecursorCut host recognizer ctx)
    (head : NatCutHeads.Head host recognizer ctx.sourceDecls plan.operand) :
    (rankedFromSource plan).isSome = (NatCutHeads.select ctx.target ctx.geometry.code 0 head).active := by
  rw [rankedFromSource, NatCutHeads.Head.detect_complete head, Option.bind_some, plan.rankedReduct_available]
  rfl

theorem rankedFromSource_sound (plan : RecursorCut host recognizer ctx)
    (found : (rankedFromSource plan).isSome = true) : ConstructorCase plan.moved := by
  unfold rankedFromSource at found
  cases witnessed : NatCutHeads.Head.detect host recognizer ctx.sourceDecls plan.operand with
  | none =>
    rw [witnessed] at found
    contradiction
  | some head =>
    rw [witnessed, Option.bind_some, plan.rankedReduct_available] at found
    cases chosen : sourceSelection plan head with
    | mk choice reads =>
      rw [chosen] at found
      cases choice with
      | zero => exact .inl reads
      | successor pred => exact .inr ⟨pred, reads⟩
      | pending _ => contradiction

noncomputable def ranked (plan : RecursorCut host recognizer ctx) (generators : Option (FiniteGenerators ctx.new)) :
    Option {next : NativeCutProof ctx.target // NatCutHeads.Root plan.compiled next} :=
  (rankedFromSource plan).orElse fun _ => generators.bind (rankedReduct plan)

theorem ranked_exact (plan : RecursorCut host recognizer ctx) (generators : FiniteGenerators ctx.new) :
    (ranked plan (some generators)).isSome = true ↔ ConstructorCase plan.moved := by
  unfold ranked
  cases source : rankedFromSource plan with
  | none => exact rankedReduct_exact plan generators
  | some head =>
    have exact := rankedFromSource_sound plan (congrArg Option.isSome source)
    exact ⟨fun _ => exact, fun _ => rfl⟩

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.UniformNatHead
