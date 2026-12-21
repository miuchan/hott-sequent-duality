import CubicalCanonicalConversionClosure
import CubicalUnitalCutReadback
import CubicalLexicalDirectReductionContexts
import CubicalNativeWrittenReflectionBoundary
import CubicalParameterPathConfluenceObstruction

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma

open FormationCompiler (Derivation UnitalPullStep)
open ScheduledRussellProducts (Small)

noncomputable def unitalFormations : FormationCanonicalization where
  normalize := Derivation.unital
  idempotent := UnitalPullStep.unital_idempotent

namespace Conversions

abbrev RespectsUnital (registry : Conversions) : Prop := unitalFormations.Respects registry

/-- Preserve every earlier successful conversion, while identifying
formation keys up to the unit and composition laws. Agreement of all
forced composite paths is necessary and sufficient. -/
theorem exists_unital_completion_iff (base : Conversions) :
    (∃ receiver, base.Extends receiver ∧ receiver.RespectsUnital ∧ receiver.Composes) ↔
      unitalFormations.Compatible base :=
  unitalFormations.exists_completion_iff base

theorem RespectsUnital.replay {registry : Conversions} (respects : registry.RespectsUnital)
    {context : Presheaf.{0}} {before after : Small context}
    {source source' : Derivation context before} {target target' : Derivation context after}
    (sameSource : source.unital = source'.unital) (sameTarget : target.unital = target'.unital) :
    registry.query source target = registry.query source' target' :=
  respects sameSource sameTarget

end Conversions

namespace SurfaceReading

/-- A complete unital observation is sufficient to replay conversion
to an unchanged checking goal, with its original selected map and
section. The reconstructed term keeps the replaced operand's tree. -/
theorem coerce_of_unital_eq {context : Presheaf.{0}} {scope : Telescope context count}
    {registry : Conversions} (invariant : registry.RespectsUnital)
    {first next : SurfaceReading scope} (same : first.inferredMember.unital = next.inferredMember.unital)
    {type : Small context} {target : Derivation context type} {original : SurfaceAt scope target}
    (accepted : first.coerce registry target = some original) :
    ∃ result : SurfaceAt scope target, next.coerce registry target = some result ∧
      original.member = result.member ∧ result.term.ruleTree = next.term.ruleTree := by
  cases first with
  | mk leftType leftMember leftTerm =>
    cases next with
    | mk rightType rightMember rightTerm =>
      change InferredMember.mk leftType leftMember leftTerm.read.formation.unital =
        InferredMember.mk rightType rightMember rightTerm.read.formation.unital at same
      obtain ⟨types, members, formations⟩ := (InferredMember.mk.injEq ..).mp same
      subst rightType
      have equalMembers := eq_of_heq members
      have equalFormations := eq_of_heq formations
      let first : SurfaceReading scope := ofDecorated leftTerm
      let next : SurfaceReading scope := ofDecorated rightTerm
      obtain ⟨iso, chosen, rfl⟩ := (first.coerce_exact registry target original).mp accepted
      have replayed := (invariant.replay equalFormations rfl).symm.trans chosen
      let result : SurfaceAt scope target := ⟨convert iso rightMember, .convert target iso rightTerm, rfl⟩
      exact ⟨result, (next.coerce_exact registry target result).mpr ⟨iso, replayed, rfl⟩,
        congrArg (convert iso) equalMembers, rfl⟩

end SurfaceReading

namespace LexicalRussell.Direct.CutSource

open CutBoundary (PrincipalComputation)
open Lexical (SubstitutionContext)

variable {host : Host}

theorem Derives.extendUnitalRegistry {context : Presheaf.{0}} {scope : Telescope context count}
    {decls : VariableDeclarations scope} {written : CutSource scope decls} {read : SurfaceReading scope}
    (checked : Derives host written read) (compatible : unitalFormations.Compatible host.lexical.conversions) :
    Derives (host.withConversions (unitalFormations.completion host.lexical.conversions)) written read :=
  checked.extendRegistry (FormationCanonicalization.completion_extends compatible)

private theorem SurfaceAt.reading_eq_of_member {context : Presheaf.{0}} {scope : Telescope context count}
    {type : Small context} {target : Derivation context type} {first next : SurfaceAt scope target}
    (same : first.member = next.member) :
    (SurfaceReading.ofDecorated first.term).inferredMember = (SurfaceReading.ofDecorated next.term).inferredMember := by
  change InferredMember.mk type first.member first.term.read.formation =
    InferredMember.mk type next.member next.term.read.formation
  rw [first.formation, next.formation, same]

/-- A fixed built type ascription turns replacement by an equal
unital observation into an equality of complete literal observations.
This supplies the exact premise used by all written term contexts. -/
theorem Derives.ascribeBuilt_unital_replacement {context : Presheaf.{0}} {scope : Telescope context count}
    {decls : VariableDeclarations scope} {type : Expr .formation count scope.dimensionCount}
    {first next : CutSource scope decls} {before after : SurfaceReading scope} {formed : Lexical.TypeReading context}
    {original : SurfaceAt scope formed.expected.form} (invariant : host.lexical.conversions.RespectsUnital)
    (formation : Forms host scope decls type formed) (left : Derives host first before) (right : Derives host next after)
    (selected : before.coerce host.lexical.conversions formed.expected.form = some original)
    (same : before.inferredMember.unital = after.inferredMember.unital) :
    Nonempty (PrincipalComputation host (.ascribeBuilt type first) (.ascribeBuilt type next)) := by
  obtain ⟨result, replayed, sameMember, _⟩ := SurfaceReading.coerce_of_unital_eq invariant same selected
  exact ⟨⟨_, _, .ascribeBuilt formation left selected, .ascribeBuilt formation right replayed,
    SurfaceAt.reading_eq_of_member sameMember⟩⟩

theorem Derives.ascribeBuiltCode_unital_replacement {context : Presheaf.{0}} {scope : Telescope context count}
    {decls : VariableDeclarations scope} {code : Expr .code count scope.dimensionCount}
    {first next : CutSource scope decls} {before after : SurfaceReading scope} {formed : Reading context}
    {original : SurfaceAt scope formed.formed.expected.form} (invariant : host.lexical.conversions.RespectsUnital)
    (formation : Forms host scope decls code formed) (left : Derives host first before) (right : Derives host next after)
    (selected : before.coerce host.lexical.conversions formed.formed.expected.form = some original)
    (same : before.inferredMember.unital = after.inferredMember.unital) :
    Nonempty (PrincipalComputation host (.ascribeBuiltCode code first) (.ascribeBuiltCode code next)) := by
  obtain ⟨result, replayed, sameMember, _⟩ := SurfaceReading.coerce_of_unital_eq invariant same selected
  refine ⟨⟨_, _, .ascribeBuiltCode formation left selected, .ascribeBuiltCode formation right replayed,
    SurfaceAt.reading_eq_of_member ?_⟩⟩
  rw [formed.atDecodedFormation_member, formed.atDecodedFormation_member, sameMember]

theorem identityCut_unital_reading {context : Presheaf.{0}} {scope : Telescope context count}
    (read : SurfaceReading scope) :
    (read.pull scope (Map.identityMap context)).inferredMember.unital = read.inferredMember.unital := by
  rw [read.pull_reading scope (Map.identityMap context)]
  exact read.inferredMember.unital_pull_identity

theorem nestedCut_unital_reading {old middle new : Presheaf.{0}}
    {source : Telescope old l} (read : SurfaceReading source) (between : Telescope middle m) (target : Telescope new n)
    (outer : Map middle old) (inner : Map new middle) :
    ((read.pull between outer).pull target inner).inferredMember.unital =
      (read.pull target (inner.thenMap outer)).inferredMember.unital := by
  rw [(read.pull between outer).pull_reading target inner, read.pull_reading target (inner.thenMap outer)]
  change ((read.pull between outer).inferredMember.onPullback inner).unital =
    (read.inferredMember.onPullback (inner.thenMap outer)).unital
  rw [read.pull_reading between outer]
  exact read.inferredMember.unital_pull_compose outer inner

/-- The two actual written equations use the typed identity context
and composition of the two written substitutions with their geometries. -/
inductive UnitalCutShape : {context : Presheaf.{0}} → {count : Nat} → {scope : Telescope context count} →
    {decls : VariableDeclarations scope} → CutSource scope decls → CutSource scope decls → Prop
  | identity {context : Presheaf.{0}} {scope : Telescope context count} {decls : VariableDeclarations scope}
      (term : CutSource scope decls) : UnitalCutShape (.cut (identityCutContext decls) term) term
  | fuse {first : SubstitutionContext} {new : Presheaf.{0}} (target : Telescope new count)
      (decls : VariableDeclarations target)
      {written : LexicalSubstitution first.m first.target.dimensionCount count target.dimensionCount}
      (geometry : LexicalSubstitution.Geometry first.target target written)
      (term : CutSource first.source first.sourceDecls) :
      UnitalCutShape (.cut (first.next target decls geometry) (.cut first term))
        (.cut (first.thenDo target decls geometry) term)

theorem UnitalCutShape.recheck {context : Presheaf.{0}} {scope : Telescope context count}
    {decls : VariableDeclarations scope} {first next : CutSource scope decls} (move : UnitalCutShape first next)
    {read : SurfaceReading scope} (checked : Derives host first read) :
    ∃ result, Derives host next result ∧ read.inferredMember.unital = result.inferredMember.unital := by
  cases move with
  | identity term =>
    have accepted := checked.accepts
    change (eliminate host term).map (fun reading => reading.pull _ (Map.identityMap _)) = some read at accepted
    obtain ⟨body, atBody, rfl⟩ := Option.map_eq_some_iff.mp accepted
    exact ⟨body, eliminate_reflects host term body atBody, identityCut_unital_reading body⟩
  | @fuse _ first _ target decls _ geometry term =>
    have accepted := checked.accepts
    change ((eliminate host term).map (fun reading => reading.pull first.target first.geometry.map)).map
      (fun reading => reading.pull target geometry.map) = some read at accepted
    obtain ⟨staged, atStaged, rfl⟩ := Option.map_eq_some_iff.mp accepted
    obtain ⟨body, atBody, rfl⟩ := Option.map_eq_some_iff.mp atStaged
    exact ⟨_, .cut (eliminate_reflects host term body atBody),
      nestedCut_unital_reading body first.target target first.geometry.map geometry.map⟩

theorem UnitalCutShape.recheck_source {context : Presheaf.{0}} {scope : Telescope context count}
    {decls : VariableDeclarations scope} {first next : CutSource scope decls} (move : UnitalCutShape first next)
    {read : SurfaceReading scope} (checked : Derives host next read) :
    ∃ result, Derives host first result ∧ read.inferredMember.unital = result.inferredMember.unital := by
  cases move with
  | identity term => exact ⟨_, .cut checked, (identityCut_unital_reading read).symm⟩
  | @fuse _ first _ target decls _ geometry term =>
    have accepted := checked.accepts
    change (eliminate host term).map (fun reading => reading.pull target (geometry.map.thenMap first.geometry.map)) =
      some read at accepted
    obtain ⟨body, atBody, rfl⟩ := Option.map_eq_some_iff.mp accepted
    exact ⟨_, .cut (.cut (eliminate_reflects host term body atBody)),
      (nestedCut_unital_reading body first.target target first.geometry.map geometry.map).symm⟩

theorem UnitalCutShape.decreases {context : Presheaf.{0}} {scope : Telescope context count}
    {decls : VariableDeclarations scope} {first next : CutSource scope decls} (move : UnitalCutShape first next) :
    next.reductionWeight < first.reductionWeight := by
  cases move with
  | identity term =>
    change term.reductionWeight < term.reductionWeight + 1
    omega
  | fuse target decls geometry term =>
    change term.reductionWeight + 1 < term.reductionWeight + 1 + 1
    omega

/-- A fixed type or code ascription is an actual written frame at
which the registry can replay the two unital cut equations exactly. -/
inductive AscribedUnitalShape : {context : Presheaf.{0}} → {count : Nat} → {scope : Telescope context count} →
    {decls : VariableDeclarations scope} → CutSource scope decls → CutSource scope decls → Prop
  | typed {context : Presheaf.{0}} {scope : Telescope context count} {decls : VariableDeclarations scope}
      (type : Expr .formation count scope.dimensionCount) {first next : CutSource scope decls}
      (move : UnitalCutShape first next) : AscribedUnitalShape (.ascribeBuilt type first) (.ascribeBuilt type next)
  | coded {context : Presheaf.{0}} {scope : Telescope context count} {decls : VariableDeclarations scope}
      (code : Expr .code count scope.dimensionCount) {first next : CutSource scope decls}
      (move : UnitalCutShape first next) : AscribedUnitalShape (.ascribeBuiltCode code first) (.ascribeBuiltCode code next)

def checkedUnitalCuts (host : Host) : RootRelation :=
  ⟨fun first next => AscribedUnitalShape first next ∧ Nonempty (PrincipalComputation host first next)⟩

theorem AscribedUnitalShape.checked {context : Presheaf.{0}} {scope : Telescope context count}
    {decls : VariableDeclarations scope} {first next : CutSource scope decls}
    (move : AscribedUnitalShape first next) (invariant : host.lexical.conversions.RespectsUnital)
    {read : SurfaceReading scope} (accepted : Derives host first read) : (checkedUnitalCuts host).moves first next := by
  refine ⟨move, ?_⟩
  cases move with
  | typed type step =>
    cases accepted with
    | ascribeBuilt formed body selected =>
      obtain ⟨_, nextAt, same⟩ := step.recheck body
      exact Derives.ascribeBuilt_unital_replacement invariant formed body nextAt selected same
  | coded code step =>
    cases accepted with
    | ascribeBuiltCode formed body selected =>
      obtain ⟨_, nextAt, same⟩ := step.recheck body
      exact Derives.ascribeBuiltCode_unital_replacement invariant formed body nextAt selected same

theorem AscribedUnitalShape.checked_of_target {context : Presheaf.{0}} {scope : Telescope context count}
    {decls : VariableDeclarations scope} {first next : CutSource scope decls}
    (move : AscribedUnitalShape first next) (invariant : host.lexical.conversions.RespectsUnital)
    {read : SurfaceReading scope} (accepted : Derives host next read) : (checkedUnitalCuts host).moves first next := by
  refine ⟨move, ?_⟩
  cases move with
  | typed type step =>
    cases accepted with
    | ascribeBuilt formed body selected =>
      obtain ⟨_, firstAt, same⟩ := step.recheck_source body
      obtain ⟨back⟩ := Derives.ascribeBuilt_unital_replacement invariant formed body firstAt selected same
      exact ⟨⟨back.after, back.before, back.targetAt, back.sourceAt, back.reads.symm⟩⟩
  | coded code step =>
    cases accepted with
    | ascribeBuiltCode formed body selected =>
      obtain ⟨_, firstAt, same⟩ := step.recheck_source body
      obtain ⟨back⟩ := Derives.ascribeBuiltCode_unital_replacement invariant formed body firstAt selected same
      exact ⟨⟨back.after, back.before, back.targetAt, back.sourceAt, back.reads.symm⟩⟩

theorem checkedUnitalCuts_sound (host : Host) : RootSound (checkedUnitalCuts host) host := by
  rintro _ _ _ _ _ _ ⟨_, ⟨actual⟩⟩
  exact .principal actual

/-- Checking after either ascribed cut contraction succeeds exactly
on the same inputs, with the same literal inferred observation. -/
theorem AscribedUnitalShape.observe_eq {context : Presheaf.{0}} {scope : Telescope context count}
    {decls : VariableDeclarations scope} {first next : CutSource scope decls}
    (move : AscribedUnitalShape first next) (invariant : host.lexical.conversions.RespectsUnital) :
    observe host first = observe host next := by
  cases accepted : eliminate host first with
  | some read => exact (checkedUnitalCuts_sound host (move.checked invariant
      (eliminate_reflects host first read accepted))).observe_eq
  | none =>
    cases rejected : eliminate host next with
    | none => simp only [← observe_exact, accepted, rejected, Option.map_none]
    | some read => exact (checkedUnitalCuts_sound host (move.checked_of_target invariant
        (eliminate_reflects host next read rejected))).observe_eq

theorem checkedUnitalCuts_decreasing (host : Host) : RootDecreasing (checkedUnitalCuts host) := by
  rintro _ _ _ _ _ _ ⟨shape, _⟩
  cases shape with
  | typed _ step | coded _ step =>
    have smaller := step.decreases
    simp only [reductionWeight]
    omega

theorem checkedUnitalCuts_stronglyNormalizing {context : Presheaf.{0}} {scope : Telescope context count}
    {decls : VariableDeclarations scope} :
    WellFounded (fun next first : CutSource scope decls => ContextStep (checkedUnitalCuts host) first next) :=
  ContextStep.stronglyNormalizing (checkedUnitalCuts_decreasing host)

/-- The cut contractions, once checked at the fixed ascription, lift
through all original contextual rules and retain exact observations. -/
theorem checkedUnitalCuts_recheck {context : Presheaf.{0}} {scope : Telescope context count}
    {decls : VariableDeclarations scope} {first next : CutSource scope decls}
    (step : ContextStep (checkedUnitalCuts host) first next) {read : SurfaceReading scope}
    (checked : Derives host first read) : ∃ result, Derives host next result ∧ read.inferredMember = result.inferredMember :=
  (step.toEquality (checkedUnitalCuts_sound host)).transport checked

namespace UnitalReplayExample

open NamedReflection (identityPayloadHost numeralRead)
open PathConfluenceObstruction (eqIso registry)
open PresheafNat (terminal)

private def goal {context : Presheaf.{0}} (scope : Telescope context count) : Lexical.TypeReading context :=
  ⟨⟨_, (numeralRead scope 7).formation⟩, none⟩

private noncomputable def receiver : Host :=
  { identityPayloadHost with lexical :=
    { identityPayloadHost.lexical with conversions := registry, typeName := fun scope _ => some (goal scope).expected } }

private theorem stable : receiver.lexical.conversions.RespectsUnital := by
  intro _ _ _ _ _ _ _ _ _
  rfl

private abbrev outer := Telescope.empty terminal
private abbrev line := Telescope.dimension outer
private abbrev outerDecls := VariableDeclarations.default outer
private abbrev lineDecls := outerDecls.dimensionExtension
private def name : CutSource line lineDecls := .name 0
private def unit := identityCutContext lineDecls
private def written : Expr .formation 0 line.dimensionCount := .name 0
private def ascribed (term : CutSource line lineDecls) : CutSource line lineDecls := .ascribeBuilt written term

private theorem base : Derives receiver name (numeralRead line 7) := .name rfl

private theorem selected (reading : SurfaceReading line) (same : reading.type = (goal line).expected.type) :
    reading.coerce receiver.lexical.conversions (goal line).expected.form =
      some ⟨convert (eqIso same) reading.member, .convert (goal line).expected.form (eqIso same) reading.term, rfl⟩ := by
  apply ((reading.coerce_exact receiver.lexical.conversions (goal line).expected.form) _).mpr
  refine ⟨eqIso same, ?_, rfl⟩
  classical
  change (if available : reading.type = (goal line).expected.type then some (eqIso available) else none) = some (eqIso same)
  exact dite_eq_left same

private theorem ascribed_checked {term : CutSource line lineDecls} {reading : SurfaceReading line}
    (checked : Derives receiver term reading) (same : reading.type = (goal line).expected.type) :
    ∃ result, Derives receiver (ascribed term) result :=
  ⟨_, .ascribeBuilt (.typeName rfl) checked (selected reading same)⟩

/-- Two typed identity cuts on a named numeral contract under an
actual path abstraction, keeping the complete original output from
the checker. The original inner formations contain the two pulls. -/
theorem twice_identity_inside_path :
    let first := CutSource.pathAbstract (ascribed (.cut unit (.cut unit name)))
    let final := CutSource.pathAbstract (ascribed name)
    ∃ left right : SurfaceReading outer,
      Derives receiver first left ∧ Derives receiver final right ∧
      ContextSteps (checkedUnitalCuts receiver) first final ∧ left.inferredMember = right.inferredMember := by
  intro first final
  let original := numeralRead line 7
  let once := original.pull line (Map.identityMap _)
  let twice := once.pull line (Map.identityMap _)
  have rightAt : Derives receiver (.cut unit name) once := .cut base
  have leftAt : Derives receiver (.cut unit (.cut unit name)) twice := .cut rightAt
  have onceType : once.type = original.type := original.type.reindex_identity
  have twiceType : twice.type = original.type := once.type.reindex_identity.trans onceType
  obtain ⟨left, fromLeft⟩ := ascribed_checked leftAt twiceType
  obtain ⟨middle, atMiddle⟩ := ascribed_checked rightAt onceType
  have eraseLeft : (checkedUnitalCuts receiver).moves (ascribed (.cut unit (.cut unit name))) (ascribed (.cut unit name)) :=
    (AscribedUnitalShape.typed written (.identity (.cut unit name))).checked stable fromLeft
  have eraseRight : (checkedUnitalCuts receiver).moves (ascribed (.cut unit name)) (ascribed name) :=
    (AscribedUnitalShape.typed written (.identity name)).checked stable atMiddle
  have firstStep := ContextStep.pathAbstract (ContextStep.root eraseLeft)
  have nextStep := ContextStep.pathAbstract (ContextStep.root eraseRight)
  obtain ⟨afterOne, checked, same⟩ := checkedUnitalCuts_recheck firstStep (.pathAbstract fromLeft)
  obtain ⟨right, fromRight, sameAgain⟩ := checkedUnitalCuts_recheck nextStep checked
  exact ⟨_, right, .pathAbstract fromLeft, fromRight, .more firstStep (.single nextStep), same.trans sameAgain⟩

end UnitalReplayExample

end LexicalRussell.Direct.CutSource

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma
