import CubicalParameterValueConversion
import CubicalParameterOperandTransport

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.ParameterRaw

open FormationCompiler (Comparison)
open MixedSubstitution (Code)
open ScheduledRussellProducts (Small)

/-- This auxiliary relation transports checker evidence across an
operand replacement. It is used only for rechecking, and adds no
steps to evaluation-generated conversion. -/
private def observationReplacement (registry : Conversions) : RootRule where
  moves first next := ∃ left right, ParameterElaborates registry first left ∧
    ParameterElaborates registry next right ∧ left.inferredMember = right.inferredMember

private theorem observationReplacement_preserves (registry : Conversions) :
    CheckPreserving (observationReplacement registry) registry := by
  intro _ _ _ _ _ replacement _ checked
  obtain ⟨_, right, first, next, same⟩ := replacement
  cases checked.unique first
  exact ⟨right, next, same⟩

namespace Operator

/-- Recheck a whole head after independently replacing the terms in
its dependent operand table by terms with identical inferred data.
Only the original assembled term needs a supplied acceptance proof. -/
theorem recheckPointwise {context : Presheaf.{0}} {scope : Telescope context count}
    {registry : Conversions} (head : Operator (.of scope)) (before after : head.Operands)
    {input : Typed scope} (accepted : (head.build before).infer registry = some input)
    (reads : ∀ i, ∃ left right, (before i).infer registry = some left ∧
      (after i).infer registry = some right ∧ left.inferredMember = right.inferredMember) :
    ∃ output, (head.build after).infer registry = some output ∧ input.inferredMember = output.inferredMember := by
  have path : ContextSteps (observationReplacement registry) (head.build before) (head.build after) := by
    apply head.buildPointwise before after
    intro i
    obtain ⟨_, _, left, right, same⟩ := reads i
    exact .single (.root ⟨_, _, infer_sound left, infer_sound right, same⟩)
  exact path.recheck (observationReplacement_preserves registry) accepted

/-- Conversion is a congruence for every annotated ordinary and
cubical operator, including all whole walls of a Kan operator in
their actual scopes. The rebuilt term rechecks with the same data. -/
theorem buildPointwiseConvertible {context : Presheaf.{0}} {scope : Telescope context count}
    {registry : Conversions} (head : Operator (.of scope)) (before after : head.Operands)
    {input : Typed scope} (accepted : (head.build before).infer registry = some input)
    (convertible : ∀ i, EvaluationConvertible registry (before i) (after i)) :
    EvaluationConvertible registry (head.build before) (head.build after) ∧
      ∃ output, (head.build after).infer registry = some output ∧ input.inferredMember = output.inferredMember := by
  obtain ⟨output, rechecked, same⟩ := head.recheckPointwise before after accepted (fun i => by
    obtain ⟨⟨left, first⟩, ⟨right, next⟩⟩ := (convertible i).accepted
    have leftRead := (infer_iff _ _ _).mpr first
    have rightRead := (infer_iff _ _ _).mpr next
    exact ⟨left, right, leftRead, rightRead, (convertible i).inferredMember_eq leftRead rightRead⟩)
  let common i := Classical.choose (convertible i).join
  have leftPath : EvaluationSteps registry (head.build before) (head.build common) :=
    head.buildPointwise before common (fun i => (Classical.choose_spec (convertible i).join).1)
  have rightPath : EvaluationSteps registry (head.build after) (head.build common) :=
    head.buildPointwise after common (fun i => (Classical.choose_spec (convertible i).join).2)
  exact ⟨(EvaluationConvertible.of_path leftPath (infer_sound accepted)).trans
    (EvaluationConvertible.of_path rightPath (infer_sound rechecked)).symm, output, rechecked, same⟩

private theorem acceptedRows {context : Presheaf.{0}} {scope : Telescope context count}
    {registry : Conversions} (head : Operator (.of scope)) (operands : head.Operands)
    {input : Typed scope} (accepted : (head.build operands).infer registry = some input) :
    ∀ i, ∃ read, ParameterElaborates registry (operands i) read := by
  let wellTyped (layer : (op : Operator (.of scope)) × op.Operands) :=
    ∀ i, ∃ read, ParameterElaborates registry (layer.2 i) read
  change wellTyped ⟨head, operands⟩
  exact Eq.mp (congrArg wellTyped (head.layer_build operands)) (accepted_operand (infer_sound accepted))

theorem replaceConvertible {context : Presheaf.{0}} {scope : Telescope context count}
    {registry : Conversions} (head : Operator (.of scope)) (operands : head.Operands)
    {input : Typed scope} (accepted : (head.build operands).infer registry = some input)
    (index : Fin head.arity) {next : (head.operandScope index).Term}
    (converted : EvaluationConvertible registry (operands index) next) :
    EvaluationConvertible registry (head.build operands) (head.build (head.replace operands index next)) ∧
      ∃ output, (head.build (head.replace operands index next)).infer registry = some output ∧
        input.inferredMember = output.inferredMember := by
  apply head.buildPointwiseConvertible operands _ accepted
  intro i
  by_cases selected : i = index
  · subst i
    simpa only [Operator.replace_same] using converted
  · rw [Operator.replace_other operands selected next]
    obtain ⟨_, acceptedRow⟩ := head.acceptedRows operands accepted i
    exact .refl acceptedRow

end Operator

/-- A typed path from an outer term position to one hole. Each frame
retains the actual scopes and all the unchanged written operands. -/
inductive OperandContext (hole : RawScope) : RawScope → Type 1
  | here : OperandContext hole hole
  | frame {outer : RawScope} (head : Operator outer) (operands : head.Operands) (index : Fin head.arity)
      (inside : OperandContext hole (head.operandScope index)) : OperandContext hole outer

namespace OperandContext

def plug {hole : RawScope} : {outer : RawScope} → OperandContext hole outer → hole.Term → outer.Term
  | _, .here, term => term
  | _, .frame head operands index inside, term => head.build (head.replace operands index (inside.plug term))

/-- Arbitrarily deep replacement by a convertible term preserves
checking and conversion, including at a hole within a whole wall. -/
theorem congruence {hole outer : RawScope} (enclosing : OperandContext hole outer)
    {registry : Conversions} {first next : hole.Term} (converted : EvaluationConvertible registry first next)
    {input : Typed outer.telescope} (accepted : (enclosing.plug first).infer registry = some input) :
    EvaluationConvertible registry (enclosing.plug first) (enclosing.plug next) ∧
      ∃ output, (enclosing.plug next).infer registry = some output ∧ input.inferredMember = output.inferredMember := by
  induction enclosing with
  | here =>
    obtain ⟨output, final⟩ := converted.accepted.2
    have exactRead := (infer_iff _ _ _).mpr final
    exact ⟨converted, output, exactRead, converted.inferredMember_eq accepted exactRead⟩
  | frame head operands index inside ih =>
    let before := head.replace operands index (inside.plug first)
    change (head.build before).infer registry = some input at accepted
    obtain ⟨read, rebuilt⟩ : ∃ read, ParameterElaborates registry (inside.plug first) read := by
      simpa only [before, Operator.replace_same] using head.acceptedRows before accepted index
    obtain ⟨moves, _⟩ := ih ((infer_iff _ _ _).mpr rebuilt)
    have exactMoves : EvaluationConvertible registry (before index) (inside.plug next) := by
      simpa only [before, Operator.replace_same] using moves
    have result := head.replaceConvertible before accepted index exactMoves
    simpa only [plug, before, Operator.replace_replace_same] using result

end OperandContext

theorem normalizeValueEvaluation_supplied {context : Presheaf.{0}} {scope : Telescope context count}
    {registry : Conversions} {raw : ParameterRaw scope} {input : Typed scope}
    (accepted : raw.infer registry = some input) (head : (raw.computes || raw.isSupplied) = true) :
    (normalizeValueEvaluation accepted).normal = suppliedReading input.inferredMember := by
  rw [Bool.or_eq_true] at head
  rcases head with computed | given
  · exact normalizeValueEvaluation_computes accepted computed
  · obtain ⟨_, _, _, rfl⟩ := (isSupplied_iff raw).mp given
    cases infer_sound accepted
    exact normalizeValueEvaluation_unique accepted (.refl _) (valueEvaluation_supplied_terminal registry _)

/-- On computation heads and supplied terms, the normal form is a
literal supplied reading. Conversion is exactly equality of that
entire reading, with formation included. -/
theorem evaluationConvertible_iff_equal_observation {context : Presheaf.{0}} {scope : Telescope context count}
    {registry : Conversions} {first next : ParameterRaw scope} {left right : Typed scope}
    (leftRead : first.infer registry = some left) (rightRead : next.infer registry = some right)
    (leftHead : (first.computes || first.isSupplied) = true) (rightHead : (next.computes || next.isSupplied) = true) :
    EvaluationConvertible registry first next ↔ left.inferredMember = right.inferredMember := by
  constructor
  · exact fun converted => converted.inferredMember_eq leftRead rightRead
  · intro same
    apply (evaluationConvertible_iff_equal_normal leftRead rightRead).mpr
    rw [normalizeValueEvaluation_supplied leftRead leftHead, normalizeValueEvaluation_supplied rightRead rightHead, same]

theorem infer_substitution {context new : Presheaf.{0}} {scope : Telescope context count}
    {registry : Conversions} {raw : ParameterRaw scope} {input : Typed scope}
    (accepted : raw.infer registry = some input) (target : Telescope new newCount)
    {change : Map new context} (written : Code new scope change) :
    (ParameterRaw.substitute target written raw).infer registry = some (Typed.substitute target written input) :=
  (infer_iff _ _ _).mpr (.substitute target written (infer_sound accepted))

/-- Formula for the literal normal form of an arbitrary written mixed
substitution. The original section and its whole formation are both
pulled back at the actual map represented by the code. -/
theorem normalizeValueEvaluation_substitution {context new : Presheaf.{0}} {scope : Telescope context count}
    {registry : Conversions} {raw : ParameterRaw scope} {input : Typed scope}
    (accepted : raw.infer registry = some input) (target : Telescope new newCount)
    {change : Map new context} (written : Code new scope change) :
    (normalizeValueEvaluation (infer_substitution accepted target written)).normal =
      .given (.pull input.inferredMember.formation change) (input.inferredMember.member.pull change) :=
  normalizeValueEvaluation_computes (infer_substitution accepted target written) rfl

/-- Equal observations suffice for conversion after substitution,
even if the original normal forms were different value constructors. -/
theorem substitution_convertible_of_equal_observation {context new : Presheaf.{0}} {scope : Telescope context count}
    {registry : Conversions} {first next : ParameterRaw scope} {left right : Typed scope}
    (leftRead : first.infer registry = some left) (rightRead : next.infer registry = some right)
    (same : left.inferredMember = right.inferredMember)
    (target : Telescope new newCount) {change : Map new context} (firstCode nextCode : Code new scope change) :
    EvaluationConvertible registry (.substitute target firstCode first) (.substitute target nextCode next) := by
  apply (evaluationConvertible_iff_equal_normal (infer_substitution leftRead target firstCode)
      (infer_substitution rightRead target nextCode)).mpr
  rw [normalizeValueEvaluation_substitution leftRead target firstCode,
    normalizeValueEvaluation_substitution rightRead target nextCode]
  exact congrArg (fun read : InferredMember context =>
    ParameterRaw.given (scope := target) (.pull read.formation change) (read.member.pull change)) same

namespace EvaluationConvertible

/-- Substitution by any checked mixed code preserves conversion and
gives a literally identical normal form on both sides. -/
theorem substitute {context new : Presheaf.{0}} {scope : Telescope context count}
    {registry : Conversions} {first next : ParameterRaw scope} (converted : EvaluationConvertible registry first next)
    (target : Telescope new newCount) {change : Map new context} (written : Code new scope change) :
    EvaluationConvertible registry (.substitute target written first) (.substitute target written next) := by
  obtain ⟨⟨left, firstRead⟩, ⟨right, nextRead⟩⟩ := converted.accepted
  have leftRead := (infer_iff _ _ _).mpr firstRead
  have rightRead := (infer_iff _ _ _).mpr nextRead
  exact substitution_convertible_of_equal_observation leftRead rightRead
    (converted.inferredMember_eq leftRead rightRead) target written written

/-- Using the composite map directly preserves conversion even when
the two substitutions use different structural codes for that map. -/
theorem substitute_same_map {context new : Presheaf.{0}} {scope : Telescope context count}
    {registry : Conversions} {first next : ParameterRaw scope} (converted : EvaluationConvertible registry first next)
    (target : Telescope new newCount) {change : Map new context} (left right : Code new scope change) :
    EvaluationConvertible registry (.substitute target left first) (.substitute target right next) := by
  obtain ⟨⟨leftTyped, firstRead⟩, ⟨rightTyped, nextRead⟩⟩ := converted.accepted
  have leftRead := (infer_iff _ _ _).mpr firstRead
  have rightRead := (infer_iff _ _ _).mpr nextRead
  exact substitution_convertible_of_equal_observation leftRead rightRead
    (converted.inferredMember_eq leftRead rightRead) target left right

end EvaluationConvertible

/-- Direct and successive substitution have strictly equal small
types. Their entire sections agree under the canonical Cartesian
comparison of the direct and iterated pullbacks. -/
theorem substitution_compares {context middle new : Presheaf.{0}} {type : Small context}
    (member : Section type) (outer : Map middle context) (inner : Map new middle) :
    (type.reindex outer).reindex inner = type.reindex (inner.thenMap outer) ∧
      convert (Comparison.factor outer inner (Comparison.canonical type (inner.thenMap outer))).iso
        (member.pull (inner.thenMap outer)) = (member.pull outer).pull inner :=
  ⟨type.reindex_compose outer inner,
    CutFreeJudgement.convert_to_pull _ (CutFreeJudgement.factor_compares outer inner member)⟩

/-- A direct cut using the composite map and two successive written
cuts have different formation sizes. The section and type may agree,
but literal evaluation conversion retains the two pull nodes. -/
theorem nested_substitution_not_convertible {context middle new : Presheaf.{0}}
    {scope : Telescope context count} {intermediate : Telescope middle middleCount} (target : Telescope new newCount)
    {registry : Conversions} {raw : ParameterRaw scope} {input : Typed scope}
    (accepted : raw.infer registry = some input)
    {outer : Map middle context} (first : Code middle scope outer)
    {inner : Map new middle} (second : Code new intermediate inner)
    (combined : Code new scope (inner.thenMap outer)) :
    ¬ EvaluationConvertible registry (.substitute target second (.substitute intermediate first raw))
      (.substitute target combined raw) := by
  intro converted
  have doubleRead := infer_substitution (infer_substitution accepted intermediate first) target second
  have directRead := infer_substitution accepted target combined
  have sizes := congrArg (fun member : InferredMember new => member.formation.size)
    (converted.inferredMember_eq doubleRead directRead)
  change input.inferredMember.formation.size + 1 + 1 = input.inferredMember.formation.size + 1 at sizes
  omega

/-- A registry can explicitly align the two formation presentations.
If it selects the canonical comparison at the nested formation,
ascribing the direct composite there gives literal conversion. -/
theorem nested_substitution_convertible_with_ascription {context middle new : Presheaf.{0}}
    {scope : Telescope context count} {intermediate : Telescope middle middleCount} (target : Telescope new newCount)
    {registry : Conversions} {raw : ParameterRaw scope} {input : Typed scope}
    (accepted : raw.infer registry = some input)
    {outer : Map middle context} (first : Code middle scope outer)
    {inner : Map new middle} (second : Code new intermediate inner)
    (combined : Code new scope (inner.thenMap outer))
    (chosen : registry.query (.pull input.inferredMember.formation (inner.thenMap outer))
          (.pull (.pull input.inferredMember.formation outer) inner) =
        some (Comparison.factor outer inner (Comparison.canonical input.type (inner.thenMap outer))).iso) :
    EvaluationConvertible registry (.substitute target second (.substitute intermediate first raw))
      (.ascribe (.pull (.pull input.inferredMember.formation outer) inner) (.substitute target combined raw)) := by
  let direct := Typed.substitute target combined input
  let original := Typed.substitute target second (Typed.substitute intermediate first input)
  let form := original.checked.derivation.formation
  let iso := (Comparison.factor outer inner (Comparison.canonical input.type (inner.thenMap outer))).iso
  let moved : TypedAt target original.type :=
    ⟨convert iso direct.checked.member, .convert form iso direct.checked.derivation⟩
  have fits : direct.coerceTo registry form = some moved :=
    (Typed.coerceTo_exact _ _ _ _).mpr ⟨iso, chosen, rfl⟩
  have exactRead := (infer_iff _ _ _).mpr
    (ParameterElaborates.ascribe form (.substitute target combined (infer_sound accepted)) fits)
  apply (evaluationConvertible_iff_equal_observation
    (infer_substitution (infer_substitution accepted intermediate first) target second) exactRead rfl rfl).mpr
  have member := (substitution_compares input.checked.member outer inner).2
  exact congrArg (fun result : Section original.type => (⟨original.type, result, form⟩ : InferredMember new)) member.symm

namespace MixedObservationExample

open DependentPaths (endpointPosition)
open MixedSubstitution (insertFace pairDimension)
open PresheafNat (terminal fibrantNat)
open Russell.UATransport (intervalProduct)

private abbrev parameter := fibrantNat.family.total
private abbrev source := Telescope.term (.empty terminal) fibrantNat
private abbrev lineScope := Telescope.dimension source
private def whole : Face (intervalProduct parameter) := ⟨fun _ => True, fun _ _ => True.intro⟩
private def target := Telescope.face lineScope whole
private def position := endpointPosition parameter false
private def site : Map parameter whole.context :=
  insertFace (pairDimension (Map.identityMap parameter) position) whole (fun _ => True.intro)

private def mixed : Code parameter target site :=
  .face (.dimension (Code.factor source (Map.identityMap parameter)) position) (fun _ => True.intro)

private def registry : Conversions := ⟨fun _ _ => none⟩
private def variableTerm : ParameterRaw target := .variable target 0
private def inferred : Typed target := .reference target 0
private def suppliedTerm : ParameterRaw target := suppliedReading inferred.inferredMember
private def suppliedTyped : Typed target := inferred.inferredMember.restore target

/-- A real mixed substitution keeps the natural-number parameter,
specializes the dimension to 0 and provides the face proof. It gives
the same normal form to a variable and its supplied reading, even
though they have different original terminal constructors. -/
theorem specializes_variable_and_supplied :
    ¬EvaluationConvertible registry variableTerm suppliedTerm ∧
      EvaluationConvertible registry (.substitute source mixed variableTerm) (.substitute source mixed suppliedTerm) := by
  refine ⟨?_, substitution_convertible_of_equal_observation (left := inferred) (right := suppliedTyped)
    rfl rfl rfl source mixed mixed⟩
  intro converted
  obtain ⟨common, fromVariable, fromSupplied⟩ := converted.join
  have stopped : Terminal (valueEvaluationRule registry) variableTerm := by
    intro _ moved
    cases moved with
    | root head => cases (valueEvaluation_root_shapes head).1
  have sameVariable := NatCubical.SimpleFunctions.ReductionPath.eq_of_normal stopped fromVariable
  have sameSupplied := NatCubical.SimpleFunctions.ReductionPath.eq_of_normal
    (valueEvaluation_supplied_terminal (scope := target) registry inferred.inferredMember) fromSupplied
  cases sameVariable.trans sameSupplied.symm

end MixedObservationExample

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.ParameterRaw
