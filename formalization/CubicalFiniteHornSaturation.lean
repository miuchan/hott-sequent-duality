import Init

namespace NatCubical.FiniteHornSaturation

universe u

variable {Fact : Type u}

/-- The background closure can already include a decidable inference
    system. Its cut law lets a proof use previously derived facts. -/
structure Closure (Fact : Type u) where
  known : List Fact → Fact → Prop
  decide : ∀ facts goal, Decidable (known facts goal)
  literal : ∀ {facts goal}, goal ∈ facts → known facts goal
  cut : ∀ {basis targets goal}, (∀ f ∈ basis, known targets f) → known basis goal → known targets goal

structure Rule (Fact : Type u) where
  premises : List Fact
  result : Fact

variable (closure : Closure Fact)

inductive Derives (basis : List Fact) (rules : List (Rule Fact)) : Fact → Prop where
  | original {term} : term ∈ basis → Derives basis rules term
  | forward (rule : Rule Fact) : rule ∈ rules → (∀ fact ∈ rule.premises, Derives basis rules fact) → Derives basis rules rule.result
  | background (usingFacts : List Fact) {goal} :
      (∀ fact ∈ usingFacts, Derives basis rules fact) → closure.known usingFacts goal → Derives basis rules goal

theorem Derives.subsume {basis nextBasis : List Fact} {rules nextRules : List (Rule Fact)}
    (uses : ∀ fact ∈ basis, Derives closure nextBasis nextRules fact)
    (includes : ∀ rule ∈ rules, rule ∈ nextRules)
    {goal : Fact} (proof : Derives closure basis rules goal) : Derives closure nextBasis nextRules goal := by
  induction proof with
  | original fact => exact uses _ fact
  | forward rule listed _ derived => exact .forward rule (includes rule listed) derived
  | background relevant _ read computed => exact .background relevant computed read

def Ready (facts : List Fact) (rule : Rule Fact) : Prop := ∀ premise ∈ rule.premises, closure.known facts premise

private def checkAll (facts : List Fact) : (premises : List Fact) → Decidable (∀ premise ∈ premises, closure.known facts premise)
  | [] => .isTrue fun _ nowhere => False.elim (List.not_mem_nil nowhere)
  | first :: next => match closure.decide facts first with
    | .isFalse no => .isFalse fun checked => no (checked first (List.mem_cons_self ..))
    | .isTrue yes =>
      match checkAll facts next with
      | .isFalse no => .isFalse fun checked => no fun x listed => checked x (List.mem_cons_of_mem _ listed)
      | .isTrue rest => .isTrue fun x listed =>
        (List.mem_cons.mp listed).elim (fun same => same.symm ▸ yes) (rest x)

structure Fire (facts : List Fact) (pending : List (Rule Fact)) where
  choice : Rule Fact
  chosen : choice ∈ pending
  ready : Ready closure facts choice
  remaining : List (Rule Fact)
  smaller : remaining.length < pending.length
  keeps : ∀ rule ∈ remaining, rule ∈ pending
  accounts : ∀ rule ∈ pending, rule = choice ∨ rule ∈ remaining

private def find (facts : List Fact) : (pending : List (Rule Fact)) →
    PSum (Fire closure facts pending) (∀ rule ∈ pending, ¬ Ready closure facts rule)
  | [] => .inr fun _ missing => False.elim (List.not_mem_nil missing)
  | first :: rest =>
    match checkAll closure facts first.premises with
    | .isTrue yes =>
      .inl ⟨first, List.mem_cons_self .., yes, rest, Nat.lt_succ_self _, fun _ => List.mem_cons_of_mem _,
        fun _ => List.mem_cons.mp⟩
    | .isFalse no =>
      match find facts rest with
      | .inr lacks =>
        .inr fun r listed => (List.mem_cons.mp listed).elim (fun same => same.symm ▸ no) (lacks r)
      | .inl found =>
        .inl ⟨found.choice, List.mem_cons_of_mem _ found.chosen, found.ready, first :: found.remaining,
          Nat.succ_lt_succ found.smaller, fun r listed =>
            (List.mem_cons.mp listed).elim (fun same => List.mem_cons.mpr (Or.inl same))
              (fun appears => List.mem_cons_of_mem _ (found.keeps r appears)),
          fun r listed => (List.mem_cons.mp listed).elim (fun same => Or.inr (List.mem_cons.mpr (Or.inl same)))
            (fun appears => (found.accounts r appears).imp id (List.mem_cons_of_mem _))⟩

structure Saturated (basis : List Fact) (rules : List (Rule Fact)) where
  facts : List Fact
  retains : ∀ fact ∈ basis, fact ∈ facts
  derivations : ∀ fact ∈ facts, Derives closure basis rules fact
  closed : ∀ rule ∈ rules, Ready closure facts rule → closure.known facts rule.result

/-- Each enabled rule can fire once. Its result is retained, so a fired
    rule is already satisfied in every later state. -/
def saturate (basis : List Fact) (pending : List (Rule Fact)) : Saturated closure basis pending :=
  match find closure basis pending with
  | .inr noRule => ⟨basis, fun _ recorded => recorded, fun _ recorded => .original recorded,
      fun rule listed enabled => (noRule rule listed enabled).elim⟩
  | .inl fire =>
    let rest := saturate (fire.choice.result :: basis) fire.remaining
    let output : Derives closure basis pending fire.choice.result :=
      .forward fire.choice fire.chosen fun premise listed =>
        .background basis (fun _ recorded => .original recorded) (fire.ready premise listed)
    ⟨rest.facts, fun x recorded => rest.retains x (List.mem_cons_of_mem _ recorded),
      fun x found => (rest.derivations x found).subsume closure
        (fun p recorded => (List.mem_cons.mp recorded).elim (fun same => same.symm ▸ output) (fun old => .original old))
        fire.keeps,
      fun rule listed ready => (fire.accounts rule listed).elim
        (fun same => same.symm ▸ closure.literal (rest.retains _ (List.mem_cons_self ..)))
        (fun pending => rest.closed rule pending ready)⟩
termination_by pending.length
decreasing_by exact fire.smaller

/-- Exactness for every source derivation over the generated rules
    and the background logic, including arbitrary interleaving. -/
theorem Saturated.exact {basis : List Fact} {rules : List (Rule Fact)} (result : Saturated closure basis rules) {goal : Fact} :
    closure.known result.facts goal ↔ Derives closure basis rules goal := by
  constructor
  · exact fun read => .background result.facts result.derivations read
  · intro proof
    induction proof with
    | original found => exact closure.literal (result.retains _ found)
    | forward rule listed _ read => exact result.closed rule listed read
    | background localFacts _ proof assembled => exact closure.cut assembled proof

end NatCubical.FiniteHornSaturation
