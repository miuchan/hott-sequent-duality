import CubicalContextualMixedPeaks

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open SimpleFunctions (ReductionJoin ReductionPath)

namespace CertifiedPeakCompletion

universe u v

-- Weak comparison includes equality, which is kept separate from
-- strict descent when projecting a certificate to the quotient.
class RankOrder (Weight : Type v) where
  lt : Weight → Weight → Prop
  le : Weight → Weight → Prop
  decideLT : DecidableRel lt
  decideLE : DecidableRel le
  founded : WellFounded lt
  ltTrans : ∀ {a b c}, lt a b → lt b c → lt a c
  leRefl : ∀ a, le a a
  leTrans : ∀ {a b c}, le a b → le b c → le a c
  leOfLt : ∀ {a b}, lt a b → le a b
  ltOfNotGe : ∀ {a b}, ¬ le b a → lt a b
  ltOrEq : ∀ {a b}, le a b → lt a b ∨ a = b

instance : RankOrder Nat where
  lt := Nat.lt
  le := Nat.le
  decideLT := fun a b => (inferInstance : Decidable (a < b))
  decideLE := fun a b => (inferInstance : Decidable (a ≤ b))
  founded := Nat.lt_wfRel.wf
  ltTrans := Nat.lt_trans
  leRefl := Nat.le_refl
  leTrans := Nat.le_trans
  leOfLt := Nat.le_of_lt
  ltOfNotGe := Nat.lt_of_not_ge
  ltOrEq := Nat.lt_or_eq_of_le

local infix:50 " ≤ᵣ " => RankOrder.le
local infix:50 " <ᵣ " => RankOrder.lt

private theorem rank_cases {Weight : Type v} [RankOrder Weight] (first next : Weight) :
    first <ᵣ next ∨ first = next ∨ next <ᵣ first := by
  letI : Decidable (next ≤ᵣ first) := RankOrder.decideLE next first
  by_cases behind : next ≤ᵣ first
  · exact (RankOrder.ltOrEq behind).elim (fun smaller => .inr (.inr smaller)) (fun same => .inr (.inl same.symm))
  · exact .inl (RankOrder.ltOfNotGe behind)

section Products

variable {First : Type u} {Second : Type v} [RankOrder First] [RankOrder Second]

private abbrev lexRank := Prod.Lex (RankOrder.lt (Weight := First)) (RankOrder.lt (Weight := Second))

private theorem lexRank_trans {a b c : First × Second} (left : lexRank a b) (right : lexRank b c) :
    lexRank a c := by
  apply Prod.lex_def.mpr
  rcases Prod.lex_def.mp left with l | ⟨sameLeft, l⟩
  · rcases Prod.lex_def.mp right with r | ⟨sameRight, _⟩
    · exact .inl (RankOrder.ltTrans l r)
    · exact .inl (sameRight ▸ l)
  · rcases Prod.lex_def.mp right with r | ⟨sameRight, r⟩
    · exact .inl (sameLeft.symm ▸ r)
    · exact .inr ⟨sameLeft.trans sameRight, RankOrder.ltTrans l r⟩

private theorem lexRank_cases (a b : First × Second) : lexRank a b ∨ a = b ∨ lexRank b a := by
  rcases rank_cases a.1 b.1 with smaller | same | larger
  · exact .inl (.left _ _ smaller)
  · rcases rank_cases a.2 b.2 with smaller | equal | larger
    · exact .inl (Prod.lex_def.mpr (.inr ⟨same, smaller⟩))
    · exact .inr (.inl (Prod.ext same equal))
    · exact .inr (.inr (Prod.lex_def.mpr (.inr ⟨same.symm, larger⟩)))
  · exact .inr (.inr (.left _ _ larger))

local instance : DecidableRel (RankOrder.lt (Weight := First)) := RankOrder.decideLT
local instance : DecidableRel (RankOrder.lt (Weight := Second)) := RankOrder.decideLT

instance [DecidableEq First] [DecidableEq Second] : RankOrder (First × Second) where
  lt := lexRank
  le a b := lexRank a b ∨ a = b
  decideLT a b := inferInstance
  decideLE a b := inferInstance
  founded := (Prod.lex ⟨RankOrder.lt, RankOrder.founded⟩ ⟨RankOrder.lt, RankOrder.founded⟩).wf
  ltTrans := lexRank_trans
  leRefl a := .inr rfl
  leTrans one two := by
    rcases one with one | rfl
    · rcases two with two | rfl
      · exact .inl (lexRank_trans one two)
      · exact .inl one
    · exact two
  leOfLt := Or.inl
  ltOfNotGe {a b} no := (lexRank_cases a b).elim id (fun later =>
    (no (later.elim (fun same => .inr same.symm) Or.inl)).elim)
  ltOrEq := id

end Products

variable {State : Type u} {Weight : Type v} [RankOrder Weight]
variable {rank : State → Weight} {base : State → State → Prop}

local instance (a b : Weight) : Decidable (a ≤ᵣ b) := RankOrder.decideLE a b

private theorem le_of_equal {a b : Weight} (same : a = b) : a ≤ᵣ b := same ▸ RankOrder.leRefl a

abbrev Signed (base : State → State → Prop) (first next : State) : Prop :=
  base first next ∨ base next first

private theorem signed_symm {first next : State} (move : Signed base first next) : Signed base next first :=
  move.elim Or.inr Or.inl

/-- A finite written certificate retains each source step and its
direction, so the normalizing choice can be computed from the data. -/
inductive Trace (base : State → State → Prop) : State → State → Type u
  | refl (source : State) : Trace base source source
  | next {source atStep target : State} (move : Signed base source atStep) (tail : Trace base atStep target) :
      Trace base source target

def Trace.vertices {source target : State} : Trace base source target → List State
  | .refl source => [source]
  | @Trace.next _ _ source _ _ _ tail => source :: tail.vertices

theorem Trace.target_mem {source target : State} (trace : Trace base source target) :
    target ∈ trace.vertices := by
  induction trace with
  | refl => exact .head _
  | next _ _ ih => exact .tail _ ih

theorem Trace.of_path {source target : State} (path : ReductionPath (Signed base) source target) :
    Nonempty (Trace base source target) := by
  induction path with
  | refl source => exact ⟨.refl source⟩
  | more move _ ih =>
    obtain ⟨tail⟩ := ih
    exact ⟨.next move tail⟩

/-- A directed certificate permits signed basis steps of weakly
decreasing rank, concatenation and replacement of an actual peak
by an edge directed towards its lower-ranked endpoint. -/
inductive Certificate (rank : State → Weight) (base : State → State → Prop) : State → State → Prop
  | refl (source : State) : Certificate rank base source source
  | basis {before after : State} (move : Signed base before after) (bound : rank after ≤ᵣ rank before) :
      Certificate rank base before after
  | trans {first next last : State} :
      Certificate rank base first next → Certificate rank base next last → Certificate rank base first last
  | peak {root first next : State} :
      Certificate rank base root first → Certificate rank base root next →
      rank next ≤ᵣ rank first → Certificate rank base first next

theorem Certificate.nonincreasing {first next : State} (path : Certificate rank base first next) :
    rank next ≤ᵣ rank first := by
  induction path with
  | refl => exact RankOrder.leRefl _
  | basis _ bound => exact bound
  | trans _ _ first next => exact RankOrder.leTrans next first
  | peak _ _ bound => exact bound

private theorem reversePath {first next : State} (path : ReductionPath (Signed base) first next) :
    ReductionPath (Signed base) next first := by
  induction path with
  | refl => exact .refl _
  | more move _ rest => exact rest.trans (.single (signed_symm move))

theorem Certificate.replay {first next : State} (proof : Certificate rank base first next) :
    ReductionPath (Signed base) first next := by
  induction proof with
  | refl => exact .refl _
  | basis move _ => exact .single move
  | trans _ _ left right => exact left.trans right
  | peak _ _ _ left right => exact (reversePath left).trans right

/-- Output of the trace compiler. It retains a visited point of least
rank and the directed certificates from both original endpoints. -/
structure CompiledTrace (rank : State → Weight) {source target : State} (trace : Trace base source target) where
  center : State
  visited : center ∈ trace.vertices
  minimum : ∀ v, v ∈ trace.vertices → rank center ≤ᵣ rank v
  fromSource : Certificate rank base source center
  fromTarget : Certificate rank base target center

def Trace.compile (rank : State → Weight) {source target : State} (trace : Trace base source target) :
    CompiledTrace rank trace :=
  match trace with
  | .refl source =>
    ⟨source, .head _, (fun point visited => by
      have same : point = source := by simpa [Trace.vertices] using visited
      subst point
      exact RankOrder.leRefl _), .refl _, .refl _⟩
  | @Trace.next _ _ start through _ move rest =>
    let later := rest.compile rank
    if firstMinimum : rank start ≤ᵣ rank later.center then
      let beforeThrough := RankOrder.leTrans firstMinimum later.fromSource.nonincreasing
      let reverseEdge := Certificate.basis (rank := rank) (signed_symm move) beforeThrough
      ⟨start, .head _, fun point visited => by
        rcases List.mem_cons.mp visited with rfl | tail
        · exact RankOrder.leRefl _
        · exact RankOrder.leTrans firstMinimum (later.minimum point tail),
        .refl _, later.fromTarget.trans (.peak later.fromSource reverseEdge firstMinimum)⟩
    else
      let centerMinimum := RankOrder.leOfLt (RankOrder.ltOfNotGe firstMinimum)
      let firstPath : Certificate rank base start later.center :=
        if follows : rank through ≤ᵣ rank start then
          (Certificate.basis (rank := rank) move follows).trans later.fromSource
        else
          .peak (.basis (signed_symm move) (RankOrder.leOfLt (RankOrder.ltOfNotGe follows))) later.fromSource centerMinimum
      ⟨later.center, .tail _ later.visited, fun point visited => by
        rcases List.mem_cons.mp visited with rfl | tail
        · exact centerMinimum
        · exact later.minimum point tail,
        firstPath, later.fromTarget⟩

variable (rank base)

/-- Quotient by weight-preserving completed certificates. No
equality of observations is a generating rule. -/
def levelSetoid : Setoid State where
  r first next := rank first = rank next ∧ Certificate rank base first next
  iseqv :=
    ⟨fun term => ⟨rfl, .refl term⟩,
      fun same => ⟨same.1.symm, .peak same.2 (.refl _) (le_of_equal same.1)⟩,
      fun one two => ⟨one.1.trans two.1, one.2.trans two.2⟩⟩

abbrev Level := Quotient (levelSetoid rank base)

def atLevel (point : State) : Level rank base :=
  Quotient.mk _ point

def levelRank : Level rank base → Weight :=
  Quotient.lift rank (fun _ _ same => same.1)

def Step (first next : Level rank base) : Prop :=
  ∃ before after, atLevel rank base before = first ∧ atLevel rank base after = next ∧
    Certificate rank base before after ∧ rank after <ᵣ rank before

theorem stronglyNormalizing : WellFounded (fun next first : Level rank base => Step rank base first next) := by
  refine Subrelation.wf ?_ (InvImage.wf (levelRank rank base) RankOrder.founded)
  rintro _ _ ⟨_, _, rfl, rfl, _, less⟩
  exact less

private theorem projected {first next : State} (path : Certificate rank base first next) :
    ReductionPath (Step rank base) (atLevel rank base first) (atLevel rank base next) := by
  rcases RankOrder.ltOrEq path.nonincreasing with less | same
  · exact .single ⟨first, next, rfl, rfl, path, less⟩
  · have equal : atLevel rank base first = atLevel rank base next :=
      Quotient.sound (s := levelSetoid rank base) ⟨same.symm, path⟩
    exact equal ▸ .refl _

theorem Trace.join {first next : State} (trace : Trace base first next) :
    ReductionJoin (Step rank base) (atLevel rank base first) (atLevel rank base next) := by
  let paths := trace.compile rank
  exact ⟨atLevel rank base paths.center, projected rank base paths.fromSource, projected rank base paths.fromTarget⟩

private def conversionSetoid : Setoid State where
  r := ReductionPath (Signed base)
  iseqv := ⟨fun point => .refl point, reversePath, fun left right => left.trans right⟩

private def forget : Level rank base → Quotient (conversionSetoid base) :=
  Quotient.lift (Quotient.mk (conversionSetoid base)) (fun _ _ same => Quotient.sound same.2.replay)

private theorem steps_preserve {first next : Level rank base} (path : ReductionPath (Step rank base) first next) :
    forget rank base first = forget rank base next := by
  induction path with
  | refl => rfl
  | more move _ rest =>
    obtain ⟨_, _, rfl, rfl, proof, _⟩ := move
    exact (Quotient.sound (s := conversionSetoid base) proof.replay).trans rest

theorem join_iff_conversion (first next : State) :
    ReductionJoin (Step rank base) (atLevel rank base first) (atLevel rank base next) ↔
      ReductionPath (Signed base) first next := by
  constructor
  · rintro ⟨_, left, right⟩
    exact Quotient.exact (s := conversionSetoid base)
      ((steps_preserve rank base left).trans (steps_preserve rank base right).symm)
  · intro path
    obtain ⟨trace⟩ := Trace.of_path path
    exact trace.join rank

theorem confluent {source first next : Level rank base}
    (left : ReductionPath (Step rank base) source first) (right : ReductionPath (Step rank base) source next) :
    ReductionJoin (Step rank base) first next := by
  obtain ⟨a, rfl⟩ := Quotient.exists_rep first
  obtain ⟨b, rfl⟩ := Quotient.exists_rep next
  exact (join_iff_conversion rank base a b).mpr (Quotient.exact (s := conversionSetoid base)
    ((steps_preserve rank base left).symm.trans (steps_preserve rank base right)))

theorem path_rank {first next : Level rank base} (path : ReductionPath (Step rank base) first next) :
    levelRank rank base next ≤ᵣ levelRank rank base first := by
  induction path with
  | refl => exact RankOrder.leRefl _
  | more move _ rest =>
    obtain ⟨_, _, rfl, rfl, _, less⟩ := move
    exact RankOrder.leTrans rest (RankOrder.leOfLt less)

theorem reaches_normal (source : Level rank base) :
    ∃ normal, ReductionPath (Step rank base) source normal ∧ ∀ target, ¬ Step rank base normal target := by
  classical
  induction source using (stronglyNormalizing rank base).induction with
  | h current descend =>
    by_cases reducible : ∃ target, Step rank base current target
    · obtain ⟨next, step⟩ := reducible
      obtain ⟨normal, remaining, terminal⟩ := descend next step
      exact ⟨normal, .more step remaining, terminal⟩
    · exact ⟨current, .refl _, fun next step => reducible ⟨next, step⟩⟩

theorem normal_minimal {first normal alternative : State}
    (reached : ReductionPath (Step rank base) (atLevel rank base first) (atLevel rank base normal))
    (terminal : ∀ next, ¬ Step rank base (atLevel rank base normal) next)
    (same : ReductionPath (Signed base) first alternative) : rank normal ≤ᵣ rank alternative := by
  obtain ⟨meeting, firstPath, alternatePath⟩ := (join_iff_conversion rank base first alternative).mpr same
  obtain ⟨finish, fromNormal, fromMeeting⟩ := confluent rank base reached firstPath
  have equal := ReductionPath.eq_of_normal terminal fromNormal
  have descends := path_rank rank base (alternatePath.trans fromMeeting)
  rw [← equal] at descends
  exact descends

end CertifiedPeakCompletion

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource
