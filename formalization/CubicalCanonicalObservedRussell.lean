import CubicalCanonicalFormationOrigin
import CubicalRawGlueReduction
import CubicalLexicalDirectEmptyCutReplay

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open FormationCompiler (Derivation UnitalPullStep)
open ScheduledRussellProducts (Small)
open SimpleFunctions (ReductionPath ReductionJoin)
open OriginCompletion (canonicalCompiler)
open CodeExposurePrincipalOrigin (RussellStep presented presented_cutFree compiler_presents)

variable {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {decls : VariableDeclarations s} {host : Host}

/-- Interpret a written observation using the actual synthesized
section and the actual host meaning. The selected code determines a
literal decoder, including its chosen fibrancy structure. -/
theorem forms_observedRussellCode {term : LexicalTerm n s.dimensionCount}
    {label : Nat} {read : SurfaceReading s}
    {meaning : Map read.type.family.total russellUniverse.{0}} {code : Map c russellUniverse.{0}}
    (checked : Lexical.Synthesizes host.lexical s decls term read)
    (offered : host.meaning s read.type label = some meaning)
    (selected : DependentRussell.observe read.member meaning = code) :
    Forms host s decls (.observe term label) (Reading.fromCode code) := by
  have found : Forms host s decls (.observe term label) (Reading.fromCarrier read.member meaning) :=
    .observe checked offered
  change Forms host s decls (.observe term label) (Reading.fromCode (DependentRussell.observe read.member meaning)) at found
  exact selected ▸ found

/-- A meaning pulled along the carrier projection computes the
literal given code at every site of the actual source telescope. -/
theorem forms_projectedRussellCode {term : LexicalTerm n s.dimensionCount}
    {label : Nat} {read : SurfaceReading s} (code : Map c russellUniverse.{0})
    (checked : Lexical.Synthesizes host.lexical s decls term read)
    (offered : host.meaning s read.type label = some (read.type.family.projection.thenMap code)) :
    Forms host s decls (.observe term label) (Reading.fromCode code) :=
  forms_observedRussellCode checked offered (Raw.RussellRootStep.observe_projection read.member code)

private theorem normalized_body_has_unital_goal {body : CutSource s decls} {read : SurfaceReading s}
    (accepted : eliminateUnital host body = some read) (goal : ExpectedType c)
    (same : inferredExpected read.inferredMember.unital = ⟨goal.type, goal.form.unital⟩) :
    ∃ selected : SurfaceAt s goal.form.unital, read = .ofDecorated selected.term := by
  cases read with
  | mk readType member term =>
    change ExpectedType.mk readType term.read.formation.unital = ⟨goal.type, goal.form.unital⟩ at same
    obtain ⟨types, forms⟩ := ExpectedType.mk.inj same
    subst readType
    have fixed : term.read.formation.unital = term.read.formation := eliminateUnital_formation_fixed accepted
    exact ⟨⟨member,term,fixed.symm.trans (eq_of_heq forms)⟩,rfl⟩

private theorem prepared_identityQuery {A : Small c} {form : Derivation c A}
    {legacy : SurfaceAt s form} {after : SurfaceAt s form.unital}
    (stable : host.lexical.conversions.RespectsUnital)
    (original : host.lexical.conversions.query legacy.term.read.formation form = some (FibrantIso.identity A)) :
    host.lexical.conversions.query after.term.read.formation form.unital = some (FibrantIso.identity A) := by
  have target : form.unital = form.unital.unital := (UnitalPullStep.unital_idempotent form).symm
  have source : legacy.term.read.formation.unital = after.term.read.formation.unital := by
    rw [legacy.formation,after.formation]
    exact target
  exact (stable.replay source target).symm.trans original

namespace CanonicalFormationOrigin

/-- The unchanged unital type of the actual body suffices. Replay
of the old identity registry query supplies the prepared identity,
even if the written type was normalized to a different formation tree. -/
theorem erase_checked_typeIdentity
    {written : Expr .formation n s.dimensionCount} {body : CutSource s decls}
    {goal : ExpectedType c} {metadata : Option goal.StandardPathHead}
    {preparedMetadata : Option (ExpectedType.StandardPathHead ⟨goal.type, goal.form.unital⟩)}
    {old : SurfaceAt s goal.form} {read : SurfaceReading s}
    (formed : Forms host s decls written ⟨goal,metadata⟩)
    (oldBody : Derives host body (.ofDecorated old.term))
    (selected : host.lexical.conversions.query old.term.read.formation goal.form = some (FibrantIso.identity goal.type))
    (prepared : Forms host s decls (UniverseReduction.normalize written) ⟨⟨goal.type,goal.form.unital⟩,preparedMetadata⟩)
    (accepted : eliminateUnital host (presented body) = some read)
    (stable : host.lexical.conversions.RespectsUnital)
    (same : inferredExpected read.inferredMember.unital = ⟨goal.type,goal.form.unital⟩)
    (free : body.SourceCutFree) :
    (system host).moves (scriptClass (.ascribeBuilt written body)) (scriptClass body) := by
  obtain ⟨current,rfl⟩ := normalized_body_has_unital_goal accepted goal same
  have query := prepared_identityQuery (legacy := old) (after := current) stable selected
  exact .inr (.inr (CodeExposurePrincipalOrigin.identityType
    (.erase formed oldBody selected) prepared accepted query free))

private theorem prepared_primitive_decode
    {written : Expr .code n s.dimensionCount} {code : Map c russellUniverse.{0}}
    (primitive : PrimitiveCode written) (typed : Forms host s decls written (Reading.fromCode code)) :
    Forms host s decls (UniverseReduction.normalize (.decode written)) (decoded (Reading.fromCode code)) := by
  cases primitive with
  | name label => exact .decode typed
  | observe witness meaning => exact .decode typed

/-- Every checked primitive code can use the legacy code identity
in the full graph. The old registry offer is replayed at the selected
native decoder, not inferred from agreement of resulting values. -/
theorem erase_checked_primitiveCodeIdentity
    {written : Expr .code n s.dimensionCount} {body : CutSource s decls}
    {code : Map c russellUniverse.{0}} {old : SurfaceAt s (Reading.fromCode code).asType.form}
    {read : SurfaceReading s} (primitive : PrimitiveCode written)
    (formed : Forms host s decls written (Reading.fromCode code))
    (oldBody : Derives host body (.ofDecorated old.term))
    (selected : host.lexical.conversions.query old.term.read.formation (Reading.fromCode code).asType.form =
      some (FibrantIso.identity (Reading.fromCode code).asType.type))
    (accepted : eliminateUnital host (presented body) = some read)
    (stable : host.lexical.conversions.RespectsUnital)
    (same : inferredExpected read.inferredMember.unital = (Reading.fromCode code).asType)
    (free : body.SourceCutFree) :
    RussellStep host (scriptClass (.ascribeBuiltCode written body)) (scriptClass body) := by
  obtain ⟨current,rfl⟩ := normalized_body_has_unital_goal accepted (Reading.fromCode code).asType same
  have query := prepared_identityQuery (legacy := old) (after := current) stable selected
  exact CodeExposurePrincipalOrigin.identityCode
    (.erase formed oldBody selected) (prepared_primitive_decode primitive formed) accepted query free

/-- A value-selected Russell observation is enough to build the
typed identity edge with an actual legacy name check. No guessed
prepared conversion or proof equality is supplied by the caller. -/
theorem erase_observedRussellIdentity
    {witness : LexicalTerm n s.dimensionCount} {meaningLabel : Nat} {witnessRead : SurfaceReading s}
    {meaning : Map witnessRead.type.family.total russellUniverse.{0}} {code : Map c russellUniverse.{0}}
    {body : CutSource s decls} {old : SurfaceAt s (Reading.fromCode code).asType.form} {read : SurfaceReading s}
    (witnessAt : Lexical.Synthesizes host.lexical s decls witness witnessRead)
    (offered : host.meaning s witnessRead.type meaningLabel = some meaning)
    (valueSelected : DependentRussell.observe witnessRead.member meaning = code)
    (oldBody : Derives host body (.ofDecorated old.term))
    (selected : host.lexical.conversions.query old.term.read.formation (Reading.fromCode code).asType.form =
      some (FibrantIso.identity (Reading.fromCode code).asType.type))
    (accepted : eliminateUnital host (presented body) = some read)
    (stable : host.lexical.conversions.RespectsUnital)
    (same : inferredExpected read.inferredMember.unital = (Reading.fromCode code).asType)
    (free : body.SourceCutFree) :
    RussellStep host (scriptClass (.ascribeBuiltCode (.observe witness meaningLabel) body)) (scriptClass body) :=
  erase_checked_primitiveCodeIdentity (.observe witness meaningLabel)
    (forms_observedRussellCode witnessAt offered valueSelected) oldBody selected accepted stable same free

/-- In the projection case the actual code is determined by the
carrier equation, for any section synthesized as the observation
witness. -/
theorem erase_projectedRussellIdentity
    {witness : LexicalTerm n s.dimensionCount} {meaningLabel : Nat} {witnessRead : SurfaceReading s}
    {code : Map c russellUniverse.{0}} {body : CutSource s decls}
    {old : SurfaceAt s (Reading.fromCode code).asType.form} {read : SurfaceReading s}
    (witnessAt : Lexical.Synthesizes host.lexical s decls witness witnessRead)
    (offered : host.meaning s witnessRead.type meaningLabel = some (witnessRead.type.family.projection.thenMap code))
    (oldBody : Derives host body (.ofDecorated old.term))
    (selected : host.lexical.conversions.query old.term.read.formation (Reading.fromCode code).asType.form =
      some (FibrantIso.identity (Reading.fromCode code).asType.type))
    (accepted : eliminateUnital host (presented body) = some read)
    (stable : host.lexical.conversions.RespectsUnital)
    (same : inferredExpected read.inferredMember.unital = (Reading.fromCode code).asType)
    (free : body.SourceCutFree) :
    RussellStep host (scriptClass (.ascribeBuiltCode (.observe witness meaningLabel) body)) (scriptClass body) :=
  erase_observedRussellIdentity witnessAt offered (Raw.RussellRootStep.observe_projection witnessRead.member code)
    oldBody selected accepted stable same free

private theorem exposes_single_cut {ctx : Lexical.SubstitutionContext}
    {body : CutSource ctx.source ctx.sourceDecls}
    (free : body.SourceCutFree)
    (nonunit : ¬ (ctx.n = ctx.m ∧ ctx.source.dimensionCount = ctx.target.dimensionCount)) :
    eliminateCanonicalExposure host (scriptClass (.cut ctx body)) = eliminateUnital host (.cut ctx (presented body)) := by
  have normal : canonicalUnitalClass (scriptClass (presented (.cut ctx body))) = scriptClass (presented (.cut ctx body)) :=
    canonicalUnital_single_nondegenerate_cut ((presented_cutFree _).mpr free) nonunit
  rw [compiler_presents,canonicalCompiler,normal]
  rfl

private theorem exposes_cutFree {body : CutSource s decls} (free : body.SourceCutFree) :
    eliminateCanonicalExposure host (scriptClass body) = eliminateUnital host (presented body) := by
  rw [compiler_presents,canonicalCompiler,((presented_cutFree _).mpr free).canonicalUnital_eq]
  rfl

private theorem optionReplay_reindex (ctx : Lexical.SubstitutionContext)
    {first next : Option (SurfaceReading ctx.source)} (replay : ReadingOptionReplay first next) :
    ReadingOptionReplay
      ((first.map (fun read => read.pull ctx.target ctx.geometry.map)).map unitalReading)
      ((next.map (fun read => read.pull ctx.target ctx.geometry.map)).map unitalReading) := by
  cases replay with
  | none => exact .none
  | some moved =>
    exact .some ((moved.to_compiled.pull ctx.target ctx.geometry.code).exactMixed.presentUnital)

/-- A certified Russell step survives an actual single cut between
different telescope widths. The canonical compiler retains the
specific reindexing map, and the native proof still retains its
checked source class. -/
theorem russell_reindexes_underCut {ctx : Lexical.SubstitutionContext}
    {first next : CutSource ctx.source ctx.sourceDecls}
    (certified : RussellStep host (scriptClass first) (scriptClass next))
    (firstFree : first.SourceCutFree) (nextFree : next.SourceCutFree)
    (nonunit : ¬ (ctx.n = ctx.m ∧ ctx.source.dimensionCount = ctx.target.dimensionCount)) :
    (system host).moves (scriptClass (.cut ctx first)) (scriptClass (.cut ctx next)) := by
  apply Or.inr
  apply Or.inr
  refine ⟨certified.1.imp (fun move => move.underCut (ctx := ctx)) (fun move => move.underCut (ctx := ctx)),?_⟩
  have native := certified.2
  rw [exposes_cutFree firstFree, exposes_cutFree nextFree] at native
  rw [exposes_single_cut firstFree nonunit, exposes_single_cut nextFree nonunit]
  exact optionReplay_reindex ctx native

end CanonicalFormationOrigin

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource
