import CubicalLexicalUniverseReduction
import CubicalLexicalBetaConfluence

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.MixedReduction

open BoundSides (Dimension)
open SimpleFunctions (ReductionPath)

/-- Reduce the written terms occurring in a universe expression in
parallel, while keeping its type and code constructors. In particular
the actual endpoints, observed term and face-local Glue function are
ordinary lexical beta operands. -/
inductive Payloads : {kind : Kind} → {n d : Nat} → Expr kind n d → Expr kind n d → Prop
  | name (label : Nat) : Payloads (.name label) (.name label)
  | pi : Payloads domain nextDomain → Payloads codomain nextCodomain →
      Payloads (.pi domain codomain) (.pi nextDomain nextCodomain)
  | sigma : Payloads domain nextDomain → Payloads codomain nextCodomain →
      Payloads (.sigma domain codomain) (.sigma nextDomain nextCodomain)
  | path : Payloads family nextFamily → ParallelTerm lower nextLower → ParallelTerm upper nextUpper →
      Payloads (.path family lower upper) (.path nextFamily nextLower nextUpper)
  | observe (meaning : Nat) : ParallelTerm term nextTerm →
      Payloads (.observe term meaning) (.observe nextTerm meaning)
  | quote : Payloads first next → Payloads (.quote first) (.quote next)
  | decode : Payloads first next → Payloads (.decode first) (.decode next)
  | glue (guard : Dimension d) (label : Nat) : Payloads base nextBase → Payloads part nextPart →
      ParallelTerm forward nextForward →
      Payloads (.glue guard base part forward label) (.glue guard nextBase nextPart nextForward label)

def developPayloads : Expr kind n d → Expr kind n d
  | .name label => .name label
  | .pi domain codomain => .pi (developPayloads domain) (developPayloads codomain)
  | .sigma domain codomain => .sigma (developPayloads domain) (developPayloads codomain)
  | .path family lower upper => .path (developPayloads family) lower.develop upper.develop
  | .observe term meaning => .observe term.develop meaning
  | .quote type => .quote (developPayloads type)
  | .decode code => .decode (developPayloads code)
  | .glue guard base part forward extension =>
    .glue guard (developPayloads base) (developPayloads part) forward.develop extension

theorem Payloads.toDevelopment {first next : Expr kind n d} (move : Payloads first next) :
    Payloads next (developPayloads first) := by
  induction move with
  | name label => exact .name label
  | pi _ _ first second => exact .pi first second
  | sigma _ _ first second => exact .sigma first second
  | path _ lower upper family => exact .path family lower.toDevelopment upper.toDevelopment
  | observe meaning term => exact .observe meaning term.toDevelopment
  | quote _ inside => exact .quote inside
  | decode _ inside => exact .decode inside
  | glue guard extension _ _ forward base part => exact .glue guard extension base part forward.toDevelopment

theorem Payloads.diamond {source left right : Expr kind n d}
    (first : Payloads source left) (second : Payloads source right) :
    ∃ joint, Payloads left joint ∧ Payloads right joint :=
  ⟨developPayloads source, first.toDevelopment, second.toDevelopment⟩

private theorem Payloads.smartQuote {first next : Expr .formation n d} (move : Payloads first next) :
    Payloads (UniverseReduction.smartQuote first) (UniverseReduction.smartQuote next) := by
  cases move with
  | decode inside => exact inside
  | name label => exact .quote (.name label)
  | pi head tail => exact .quote (.pi head tail)
  | sigma head tail => exact .quote (.sigma head tail)
  | path family lo hi => exact .quote (.path family lo hi)
  | glue guard label base part forward => exact .quote (.glue guard label base part forward)

private theorem Payloads.smartDecode {first next : Expr .code n d} (move : Payloads first next) :
    Payloads (UniverseReduction.smartDecode first) (UniverseReduction.smartDecode next) := by
  cases move with
  | quote inside => exact inside
  | name label => exact .decode (.name label)
  | pi head tail => exact .decode (.pi head tail)
  | sigma head tail => exact .decode (.sigma head tail)
  | path family lo hi => exact .decode (.path family lo hi)
  | observe meaning term => exact .decode (.observe meaning term)

theorem Payloads.normalize {first next : Expr kind n d} (move : Payloads first next) :
    Payloads (UniverseReduction.normalize first) (UniverseReduction.normalize next) := by
  induction move with
  | name name => exact .name name
  | pi _ _ first second => exact .pi first second
  | sigma _ _ first second => exact .sigma first second
  | path _ lower upper family => exact .path family lower upper
  | observe meaning term => exact .observe meaning term
  | quote _ body => exact body.smartQuote
  | decode _ body => exact body.smartDecode
  | glue guard label _ _ forward base part => exact .glue guard label base part forward

theorem Payloads.subst {first next : Expr kind n d} (move : Payloads first next)
    (change : LexicalSubstitution n d m e) :
    Payloads (first.subst change) (next.subst change) := by
  induction move generalizing m e with
  | name label => exact .name label
  | pi _ _ head tail => exact .pi (head change) (tail change.termBinder)
  | sigma _ _ head tail => exact .sigma (head change) (tail change.termBinder)
  | path _ lower upper family =>
    exact .path (family change.dimensionBinder) (lower.subst change) (upper.subst change)
  | observe meaning term => exact .observe meaning (term.subst change)
  | quote _ body => exact .quote (body change)
  | decode _ body => exact .decode (body change)
  | glue guard label _ _ forward base part =>
    exact .glue (guard.subst change.dimension) label (base change) (part change) (forward.subst change)

/-- A surrounding quote/decode contraction retains the same payload
positions. A beta step at any of those positions can be replayed
before or after the universe step, with the same result. -/
theorem commute {source first next : Expr kind n d}
    (universeStep : UniverseReduction.Step source first) (payload : Payloads source next) :
    ∃ joint, Payloads first joint ∧ UniverseReduction.Step next joint := by
  induction universeStep with
  | decodeQuote type =>
    cases payload with
    | decode inner =>
      cases inner with
      | quote body => exact ⟨_, body, .decodeQuote _⟩
  | quoteDecode code =>
    cases payload with
    | quote inner =>
      cases inner with
      | decode body => exact ⟨_, body, .quoteDecode _⟩
  | piDomain tail _ ih =>
    cases payload with
    | pi head rest =>
      obtain ⟨_, replay, reduce⟩ := ih head
      exact ⟨_, .pi replay rest, .piDomain _ reduce⟩
  | piCodomain head _ ih =>
    cases payload with
    | pi first rest =>
      obtain ⟨_, replay, reduce⟩ := ih rest
      exact ⟨_, .pi first replay, .piCodomain _ reduce⟩
  | sigmaDomain tail _ ih =>
    cases payload with
    | sigma head rest =>
      obtain ⟨_, replay, reduce⟩ := ih head
      exact ⟨_, .sigma replay rest, .sigmaDomain _ reduce⟩
  | sigmaCodomain head _ ih =>
    cases payload with
    | sigma first rest =>
      obtain ⟨_, replay, reduce⟩ := ih rest
      exact ⟨_, .sigma first replay, .sigmaCodomain _ reduce⟩
  | pathFamily lower upper _ ih =>
    cases payload with
    | path line lo hi =>
      obtain ⟨_, replay, reduce⟩ := ih line
      exact ⟨_, .path replay lo hi, .pathFamily _ _ reduce⟩
  | underQuote _ ih =>
    cases payload with
    | quote body =>
      obtain ⟨_, replay, reduce⟩ := ih body
      exact ⟨_, .quote replay, .underQuote reduce⟩
  | underDecode _ ih =>
    cases payload with
    | decode body =>
      obtain ⟨_, replay, reduce⟩ := ih body
      exact ⟨_, .decode replay, .underDecode reduce⟩
  | glueBase guard part forward label _ ih =>
    cases payload with
    | glue _ _ base other side =>
      obtain ⟨_, replay, reduce⟩ := ih base
      exact ⟨_, .glue guard label replay other side, .glueBase guard _ _ label reduce⟩
  | gluePart guard base forward label _ ih =>
    cases payload with
    | glue _ _ other part side =>
      obtain ⟨_, replay, reduce⟩ := ih part
      exact ⟨_, .glue guard label other replay side, .gluePart guard _ _ label reduce⟩

def Step (first next : Expr kind n d) : Prop := UniverseReduction.Step first next ∨ Payloads first next

abbrev Steps {kind : Kind} {n d : Nat} := ReductionPath (Step (kind := kind) (n := n) (d := d))
abbrev PayloadSteps {kind : Kind} {n d : Nat} := ReductionPath (Payloads (kind := kind) (n := n) (d := d))

/-- Erase the universe moves of a mixed schedule by normalizing each
vertex. The remaining edges are actual beta moves of term payloads. -/
theorem Steps.normalizedPayloads {first next : Expr kind n d} (path : Steps first next) :
    PayloadSteps (UniverseReduction.normalize first) (UniverseReduction.normalize next) :=
  path.lift UniverseReduction.normalize fun move => by
    rcases move with edge | payload
    · rw [edge.normalize_eq]
      exact .refl _
    · exact ReductionPath.single payload.normalize

theorem Steps.toNormalized (written : Expr kind n d) :
    Steps written (UniverseReduction.normalize written) :=
  (UniverseReduction.normalize_reaches written).lift (first := UniverseReduction.Step) (next := Step) id
    (fun edge => ReductionPath.single (Or.inl edge))

theorem join_iff_normalized_payloads {first next : Expr kind n d} :
    (∃ joint, Steps first joint ∧ Steps next joint) ↔
      (∃ joint, PayloadSteps (UniverseReduction.normalize first) joint ∧
        PayloadSteps (UniverseReduction.normalize next) joint) := by
  constructor
  · rintro ⟨joint, left, right⟩
    exact ⟨UniverseReduction.normalize joint, left.normalizedPayloads, right.normalizedPayloads⟩
  · rintro ⟨joint, left, right⟩
    exact ⟨joint,
      (Steps.toNormalized first).trans
        (left.lift (first := Payloads) (next := Step) id (fun edge => ReductionPath.single (Or.inr edge))),
      (Steps.toNormalized next).trans
        (right.lift (first := Payloads) (next := Step) id (fun edge => ReductionPath.single (Or.inr edge)))⟩

theorem confluent {source first next : Expr kind n d} (left : Steps source first) (right : Steps source next) :
    ∃ joint, Steps first joint ∧ Steps next joint :=
  join_iff_normalized_payloads.mpr
    (ReductionPath.confluent Payloads.diamond left.normalizedPayloads right.normalizedPayloads)

theorem Step.subst {first next : Expr kind n d} (move : Step first next)
    (change : LexicalSubstitution n d m e) :
    Step (first.subst change) (next.subst change) :=
  move.elim (fun step => .inl (step.subst change)) (fun step => .inr (step.subst change))

theorem Steps.subst {first next : Expr kind n d} (path : Steps first next)
    (change : LexicalSubstitution n d m e) :
    Steps (first.subst change) (next.subst change) :=
  path.lift (next := Step) (fun source => source.subst change)
    (fun move => ReductionPath.single (Step.subst move change))

abbrev AtomStep := {n d : Nat} → LexicalTerm n d → LexicalTerm n d → Prop

/-- Single-step scheduling for a given lexical term relation at one
written operand. Its other operands and type structure are literal. -/
inductive AtPayload (atom : AtomStep) : {kind : Kind} → {n d : Nat} → Expr kind n d → Expr kind n d → Prop
  | observe (label : Nat) : atom term nextTerm → AtPayload atom (.observe term label) (.observe nextTerm label)
  | piDomain (tail : Expr kind (n + 1) d) :
      AtPayload atom head nextHead → AtPayload atom (.pi head tail) (.pi nextHead tail)
  | piCodomain (head : Expr kind n d) :
      AtPayload atom tail nextTail → AtPayload atom (.pi head tail) (.pi head nextTail)
  | sigmaDomain (tail : Expr kind (n + 1) d) :
      AtPayload atom head nextHead → AtPayload atom (.sigma head tail) (.sigma nextHead tail)
  | sigmaCodomain (head : Expr kind n d) :
      AtPayload atom tail nextTail → AtPayload atom (.sigma head tail) (.sigma head nextTail)
  | pathFamily (lower upper : LexicalTerm n d) :
      AtPayload atom family nextFamily → AtPayload atom (.path family lower upper) (.path nextFamily lower upper)
  | pathLower (family : Expr kind n (d + 1)) (upper : LexicalTerm n d) :
      atom lower nextLower → AtPayload atom (.path family lower upper) (.path family nextLower upper)
  | pathUpper (family : Expr kind n (d + 1)) (lower : LexicalTerm n d) :
      atom upper nextUpper → AtPayload atom (.path family lower upper) (.path family lower nextUpper)
  | quote : AtPayload atom first next → AtPayload atom (.quote first) (.quote next)
  | decode : AtPayload atom first next → AtPayload atom (.decode first) (.decode next)
  | glueBase (guard : Dimension d) (part : Expr .formation n d) (forward : LexicalTerm n d) (label : Nat) :
      AtPayload atom base nextBase → AtPayload atom (.glue guard base part forward label) (.glue guard nextBase part forward label)
  | gluePart (guard : Dimension d) (base : Expr .formation n d) (forward : LexicalTerm n d) (label : Nat) :
      AtPayload atom part nextPart → AtPayload atom (.glue guard base part forward label) (.glue guard base nextPart forward label)
  | glueForward (guard : Dimension d) (base part : Expr .formation n d) (label : Nat) :
      atom forward nextForward → AtPayload atom (.glue guard base part forward label) (.glue guard base part nextForward label)

protected theorem Payloads.refl : {kind : Kind} → {n d : Nat} →
    (written : Expr kind n d) → Payloads written written
  | _, _, _, .name label => .name label
  | _, _, _, .pi domain codomain => .pi (.refl domain) (.refl codomain)
  | _, _, _, .sigma domain codomain => .sigma (.refl domain) (.refl codomain)
  | _, _, _, .path family lower upper => .path (.refl family) (.refl lower) (.refl upper)
  | _, _, _, .observe term meaning => .observe meaning (.refl term)
  | _, _, _, .quote type => .quote (.refl type)
  | _, _, _, .decode code => .decode (.refl code)
  | _, _, _, .glue guard base part forward label => .glue guard label (.refl base) (.refl part) (.refl forward)

theorem AtPayload.parallel {first next : Expr kind n d} (move : AtPayload ParallelTerm first next) :
    Payloads first next := by
  induction move with
  | observe label edge => exact .observe label edge
  | piDomain tail _ inside => exact .pi inside (.refl tail)
  | piCodomain head _ inside => exact .pi (.refl head) inside
  | sigmaDomain tail _ inside => exact .sigma inside (.refl tail)
  | sigmaCodomain head _ inside => exact .sigma (.refl head) inside
  | pathFamily lower upper _ inside => exact .path inside (.refl lower) (.refl upper)
  | pathLower family upper edge => exact .path (.refl family) edge (.refl upper)
  | pathUpper family lower edge => exact .path (.refl family) (.refl lower) edge
  | quote _ inside => exact .quote inside
  | decode _ inside => exact .decode inside
  | glueBase guard part forward label _ inside => exact .glue guard label inside (.refl part) (.refl forward)
  | gluePart guard base forward label _ inside => exact .glue guard label (.refl base) inside (.refl forward)
  | glueForward guard base part label edge => exact .glue guard label (.refl base) (.refl part) edge

/-- A parallel payload edge can be scheduled one position at a time,
because its source and target have the same constructor tree. -/
theorem Payloads.sequential {first next : Expr kind n d} (move : Payloads first next) :
    ReductionPath (AtPayload ParallelTerm) first next := by
  induction move with
  | name label => exact .refl _
  | observe label term => exact .single (.observe label term)
  | @pi _ _ _ _ nextHead firstTail _ _ _ head tail =>
    exact (head.lift (next := AtPayload ParallelTerm) (fun expr => .pi expr firstTail)
      (fun edge => .single (.piDomain firstTail edge))).trans
      (tail.lift (next := AtPayload ParallelTerm) (fun expr => .pi nextHead expr)
        (fun edge => .single (.piCodomain nextHead edge)))
  | @sigma _ _ _ _ nextHead firstTail _ _ _ head tail =>
    exact (head.lift (next := AtPayload ParallelTerm) (fun expr => .sigma expr firstTail)
      (fun edge => .single (.sigmaDomain firstTail edge))).trans
      (tail.lift (next := AtPayload ParallelTerm) (fun expr => .sigma nextHead expr)
        (fun edge => .single (.sigmaCodomain nextHead edge)))
  | @path _ _ _ _ nextFamily lower nextLower upper _ _ low high family =>
    exact (family.lift (next := AtPayload ParallelTerm) (fun expr => .path expr lower upper)
      (fun edge => .single (.pathFamily lower upper edge))).trans
      (.more (.pathLower nextFamily upper low) (.single (.pathUpper nextFamily nextLower high)))
  | quote _ inside =>
    exact inside.lift (next := AtPayload ParallelTerm) Expr.quote (fun edge => .single (.quote edge))
  | decode _ inside =>
    exact inside.lift (next := AtPayload ParallelTerm) Expr.decode (fun edge => .single (.decode edge))
  | @glue _ _ _ nextBase oldPart nextPart oldForward _ guard label _ _ forward base part =>
    exact (base.lift (next := AtPayload ParallelTerm) (fun expr => .glue guard expr oldPart oldForward label)
      (fun edge => .single (.glueBase guard oldPart oldForward label edge))).trans
      ((part.lift (next := AtPayload ParallelTerm) (fun expr => .glue guard nextBase expr oldForward label)
        (fun edge => .single (.gluePart guard nextBase oldForward label edge))).trans
        (.single (.glueForward guard nextBase nextPart label forward)))

abbrev InterleavingStep (first next : Expr kind n d) :=
  UniverseReduction.Step first next ∨ AtPayload ParallelTerm first next

abbrev Interleaving {kind : Kind} {n d : Nat} :=
  ReductionPath (InterleavingStep (kind := kind) (n := n) (d := d))

theorem interleaving_iff_parallel {first next : Expr kind n d} :
    Interleaving first next ↔ Steps first next := by
  constructor
  · intro serial
    exact serial.lift (first := InterleavingStep) (next := Step) id fun edge =>
      .single (edge.elim Or.inl (fun payload => Or.inr payload.parallel))
  · intro parallel
    exact parallel.lift (first := Step) (next := InterleavingStep) id fun edge =>
      edge.elim (fun universeStep => .single (.inl universeStep)) fun payload =>
        payload.sequential.lift (first := AtPayload ParallelTerm) (next := InterleavingStep) id
          (fun inside => .single (.inr inside))

theorem interleaving_confluent {source first next : Expr kind n d}
    (left : Interleaving source first) (right : Interleaving source next) :
    ∃ joint, Interleaving first joint ∧ Interleaving next joint := by
  obtain ⟨joint, mergesLeft, mergesRight⟩ :=
    confluent (interleaving_iff_parallel.mp left) (interleaving_iff_parallel.mp right)
  exact ⟨joint, interleaving_iff_parallel.mpr mergesLeft, interleaving_iff_parallel.mpr mergesRight⟩

abbrev TermRank := {n d : Nat} → LexicalTerm n d → Nat

def payloadCost (rank : TermRank) : Expr kind n d → Nat
  | .name _ => 0
  | .pi domain codomain | .sigma domain codomain => payloadCost rank domain + payloadCost rank codomain
  | .path family lower upper => payloadCost rank family + rank lower + rank upper
  | .observe term _ => rank term
  | .quote type => payloadCost rank type
  | .decode code => payloadCost rank code
  | .glue _ base part forward _ => payloadCost rank base + payloadCost rank part + rank forward

theorem payloadCost_universe_invariant (rank : TermRank) {first next : Expr kind n d}
    (move : UniverseReduction.Step first next) : payloadCost rank next = payloadCost rank first := by
  induction move <;> simp_all only [payloadCost]

theorem AtPayload.weight_eq {atom : AtomStep} {first next : Expr kind n d}
    (move : AtPayload atom first next) : next.weight = first.weight := by
  induction move <;> simp_all only [Expr.weight]

theorem AtPayload.cost_decreases {atom : AtomStep} (rank : TermRank)
    (decreases : ∀ {n d : Nat} {first next : LexicalTerm n d}, atom first next → rank next < rank first)
    {first next : Expr kind n d} (move : AtPayload atom first next) :
    payloadCost rank next < payloadCost rank first := by
  induction move
  case observe _ edge => exact decreases edge
  case pathLower _ _ edge =>
    have descends := decreases edge
    simp only [payloadCost]
    omega
  case pathUpper _ _ edge =>
    have descends := decreases edge
    simp only [payloadCost]
    omega
  case glueForward _ _ _ _ edge =>
    have descends := decreases edge
    simp only [payloadCost]
    omega
  all_goals simp only [payloadCost] at * <;> omega

/-- A rank that decreases for the chosen term computation suffices
for strong normalization of every interleaving with universe steps. -/
theorem wellFounded_with_payloads (atom : AtomStep) (rank : TermRank)
    (decreases : ∀ {n d : Nat} {first next : LexicalTerm n d}, atom first next → rank next < rank first)
    (kind : Kind) (n d : Nat) :
    WellFounded (fun next first : Expr kind n d => UniverseReduction.Step first next ∨ AtPayload atom first next) := by
  let cost : Expr kind n d → Nat := fun expr => expr.weight + payloadCost rank expr
  apply Subrelation.wf _ (measure cost).wf
  intro next first edge
  change next.weight + payloadCost rank next < first.weight + payloadCost rank first
  cases edge with
  | inl universeMove =>
    rw [payloadCost_universe_invariant rank universeMove]
    exact Nat.add_lt_add_right universeMove.decreases _
  | inr termMove =>
    rw [termMove.weight_eq]
    exact Nat.add_lt_add_left (termMove.cost_decreases rank decreases) _

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.MixedReduction
