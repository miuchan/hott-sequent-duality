import CubicalLexicalDirectLexEmptyCompaction
import CubicalLexicalDirectContextScriptRepresentatives

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open Lexical (SubstitutionContext)
open LexicalSubstitution (Geometry)
open FormationCompiler (Derivation)
open ScheduledRussellProducts (Small)
open SimpleFunctions (ReductionJoin ReductionPath)

variable {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
variable {decls : VariableDeclarations scope} {host : Host}

theorem IdentityAscriptionRoot.retainedCanonical {before after : CutSource scope decls}
    (erase : IdentityAscriptionRoot host before after) :
    canonicalMultipleCheckedEmpty host (scriptClass before) (scriptClass after) := by
  have move : ContextStep (checkedWithNameAliasRules host) before after :=
    .root (.inl (.inl (.inl (.inl (.inl (.inr erase))))))
  exact move.checkedNames_into_canonicalMultipleEmpty (by cases erase; exact Nat.le_refl _)

/-- If an equal-rank competing branch is a genuinely erasable
ascription, both arms reach its same bare child. The child's
own source telescope and cut map can be arbitrary. -/
theorem CanonicalEmptyQuoteRoot.join_after_identity_erasure
    {source quoted before child : CutSource scope decls}
    (initial : CanonicalEmptyQuoteRoot host source quoted)
    (competing : canonicalMultipleCheckedEmpty host (scriptClass source) (scriptClass before))
    (erase : IdentityAscriptionRoot host before child)
    (names : child.visibleNames = 0) (smaller : child.reductionWeight < 3) :
    ReductionJoin (lexCompactCanonicalCheckedEmpty host) (scriptClass quoted) (scriptClass before) := by
  cases initial with
  | quote quote initial allowed =>
    rename_i goal empty
    have quoteStep : canonicalMultipleCheckedEmpty host (scriptClass source) (scriptClass quote.quote) :=
      .inr ⟨_, _, .root (.quote quote initial allowed), rfl, rfl⟩
    have path : CanonicalWrittenEmptyConversion host (scriptClass quote.quote) (scriptClass child) :=
      .more (.inr quoteStep) (.more (.inl competing) (.single (.inl erase.retainedCanonical)))
    have compact := path.compact_checked empty quote.presentation.checks
      (by simp [names]) (quote.reductionWeight_eq_three.symm ▸ smaller)
    exact ⟨_, .single (witnessedCompactStep_into_lex compact),
      .single (witnessedCompactStep_into_lex (canonicalStep_into_witnessedCompact erase.retainedCanonical))⟩

theorem CanonicalEmptyQuoteRoot.variableCut_join_after_identity_erasure
    (ctx : SubstitutionContext) (index : Fin ctx.n)
    {source quoted before : CutSource ctx.target ctx.targetDecls}
    (initial : CanonicalEmptyQuoteRoot host source quoted)
    (competing : canonicalMultipleCheckedEmpty host (scriptClass source) (scriptClass before))
    (erase : IdentityAscriptionRoot host before (.cut ctx (.variable index))) :
    ReductionJoin (lexCompactCanonicalCheckedEmpty host) (scriptClass quoted) (scriptClass before) :=
  initial.join_after_identity_erasure competing erase rfl (by decide : 2 < 3)

/-- This also applies when identity unglue retains an ascribed
variable cut. The original checked Glue computation is kept. -/
theorem CanonicalEmptyQuoteRoot.identityUnglue_variableCut_join
    (ctx : SubstitutionContext) (index : Fin ctx.n)
    {formed : DependentGlue.Formation ctx.new}
    {part : CutSource (.face ctx.target formed.input.face) (ctx.targetDecls.faceExtension formed.input.face)}
    {written : Expr .formation ctx.m ctx.target.dimensionCount}
    {whole : SurfaceAt ctx.target formed.base}
    {localPart : SurfaceReading (.face ctx.target formed.input.face)}
    (boundary : CutBoundary.GluePremises host.lexical formed (.ofDecorated whole.term) localPart)
    (baseAt : Derives host (.ascribeBuilt written (.cut ctx (.variable index))) (.ofDecorated whole.term))
    (partAt : Derives host part localPart)
    (identity : host.lexical.conversions.query whole.term.read.formation formed.base =
      some (FibrantIso.identity formed.input.base))
    {quoted : CutSource ctx.target ctx.targetDecls}
    (initial : CanonicalEmptyQuoteRoot host
      (.unglue (.glue formed (.ascribeBuilt written (.cut ctx (.variable index))) part)) quoted)
    (erase : IdentityAscriptionRoot host (.ascribeBuilt written (.cut ctx (.variable index)))
      (.cut ctx (.variable index))) :
    ReductionJoin (lexCompactCanonicalCheckedEmpty host) (scriptClass quoted)
      (scriptClass (.ascribeBuilt written (.cut ctx (.variable index)))) := by
  have principal := PrincipalRoot.unglueIdentity boundary baseAt partAt identity
  have competing : ContextStep (checkedWithNameAliasRules host) _ _ :=
    .root (.inl (checkedScriptWithCutRepair_includesPrincipal host principal))
  exact initial.variableCut_join_after_identity_erasure ctx index
    (competing.checkedNames_into_canonicalMultipleEmpty principal.visibleNames_le) erase

def cutSourceTermCount (term : CutSource scope decls) : Option Nat :=
  match term with
  | .cut ctx _ => some ctx.n
  | _ => none

def ascribedCutSourceTermCount (term : CutSource scope decls) : Option Nat :=
  match term with
  | .ascribeBuilt _ child => child.cutSourceTermCount
  | _ => none

/-- Script changes preserve the number of ordinary declarations at
the source of a literal cut. -/
theorem ScriptEquivalent.cutSourceTermCount_eq {first next : CutSource scope decls}
    (same : ScriptEquivalent first next) : first.cutSourceTermCount = next.cutSourceTermCount := by
  induction same with
  | symm _ ih => exact ih.symm
  | trans _ _ left right => exact left.trans right
  | _ => rfl

theorem ScriptEquivalent.ascribedCutSourceTermCount_eq {first next : CutSource scope decls}
    (same : ScriptEquivalent first next) : first.ascribedCutSourceTermCount = next.ascribedCutSourceTermCount := by
  induction same with
  | symm _ ih => exact ih.symm
  | trans _ _ left right => exact left.trans right
  | ascribeBuilt _ child _ => exact child.cutSourceTermCount_eq
  | _ => rfl

/-- The lexicographic compaction alone cannot move between written
representatives whose weight and preorder counters are both equal. -/
theorem no_lexCompaction_at_equal_rank {first next : CutSource scope decls}
    (rank : first.lexRank = next.lexRank) :
    ¬ QuotientScriptStep (lexWitnessedEmptyCompactionRules host) (scriptClass first) (scriptClass next) := by
  intro move
  obtain ⟨actual, step, script⟩ :=
    (QuotientScriptStep.atRepresentative (lexWitnessedEmptyCompactionRules_replay host) first (scriptClass next)).mp move
  have recodes : ScriptEquivalent actual next := Quotient.exact script
  have rank' : actual.lexRank = next.lexRank :=
    Prod.ext recodes.weight_eq (congrArg preorderValue recodes.preorderWord_eq)
  have decreases := step.decreasesLex (fun root => root.2.2.1)
  have exactRank := rank'.trans rank.symm
  rcases decreases with weight | ⟨_, bits⟩
  · have equalWeight : actual.reductionWeight = first.reductionWeight := congrArg Prod.fst exactRank
    exact Nat.lt_irrefl _ (equalWeight ▸ weight)
  · have equalBits : actual.preorderRank = first.preorderRank := congrArg Prod.snd exactRank
    exact Nat.lt_irrefl _ (equalBits ▸ bits)

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.DifferentSourceQuoteExample

open FormationCompiler (Derivation)
open Lexical (SubstitutionContext)
open LexicalSubstitution (Geometry)
open PathConfluenceObstruction (eqIso registry)
open PresheafNat (terminal fibrantNat)
open ScheduledRussellProducts (Small)
open SimpleFunctions (ReductionJoin)

private def noFace : Face terminal where
  holds _ := False
  stable contradiction _ := contradiction.elim

private abbrev base := noFace.context
private abbrev scope := Telescope.face (Telescope.empty terminal) noFace
private abbrev decls := VariableDeclarations.default scope
private theorem empty : EmptyCubeContext base := fun point => point.property

private def natAt (base : Presheaf.{0}) : Small base :=
  fibrantNat.reindex ⟨fun _ => (), fun _ _ => rfl⟩

private abbrev firstBinder := natAt base
private abbrev firstExtension := Telescope.term scope firstBinder
private abbrev secondBinder := natAt firstBinder.family.total
private abbrev oldScope := Telescope.term firstExtension secondBinder
private abbrev oldDecls := (decls.termExtension (.given firstBinder)).termExtension (.given secondBinder)

private def writtenSubstitution : LexicalSubstitution 2 oldScope.dimensionCount 0 scope.dimensionCount :=
  ⟨fun _ => .name 0, fun _ => .bottom⟩

private def closedMap : Map base secondBinder.family.total :=
  ⟨fun point => (empty point).elim, fun point _ => (empty point).elim⟩

private def closure : SubstitutionContext :=
  ⟨oldScope, scope, writtenSubstitution,
    Geometry.ofMap closedMap (fun _ => Map.equal_of_apply_eq (fun point => (empty point).elim)), oldDecls, decls⟩

private abbrev bare : CutSource scope decls := .cut closure (.variable (0 : Fin 2))
private def reading : SurfaceReading scope := (oldDecls.readVariable (0 : Fin 2)).pull scope closedMap
private def goal : ExpectedType base := inferredExpected reading.inferredMember
private abbrev code : Expr .formation 0 scope.dimensionCount := .name 0
private abbrev target : CutSource scope decls := .ascribeBuilt code bare
private abbrev source : CutSource scope decls := .ascribeBuilt code target

private noncomputable def fixture : Host where
  lexical := {
    conversions := registry
    typeName {c} {_} _ _ := by
      classical
      exact if equal : c = base then some (equal.symm ▸ goal) else none
    termName _ _ := none
    pathHead _ := none
    pathBoundary _ := none
    glueBoundary _ := none
    kanBoundary _ _ := none
  }
  name _ _ := none
  meaning _ _ _ := none
  extension {_} {_} _ {_} {_} _ _ := none

private theorem offered : Forms fixture scope decls code ⟨goal, none⟩ :=
  .typeName (by classical simp [fixture])

private noncomputable def canonical : CanonicalEmptyQuote fixture decls goal empty :=
  .ofPresentation (EmptyQuotePresentation.ofEqualityRegistry rfl goal empty offered)

private theorem bareAt : Derives fixture bare reading := .cut (.variable oldDecls (0 : Fin 2))

private theorem erase : IdentityAscriptionRoot fixture target bare := by
  let checked : SurfaceAt scope goal.form := ⟨reading.member, reading.term, rfl⟩
  apply IdentityAscriptionRoot.erase offered (checked := checked) bareAt
  classical
  change (if equal : goal.type = goal.type then some (eqIso equal) else none) = some (FibrantIso.identity _)
  exact dite_eq_left rfl

private theorem competing : ContextStep (checkedWithNameAliasRules fixture) source target :=
  .ascribeBuilt code (.root (.inl (.inl (.inl (.inl (.inl (.inr erase)))))))

private theorem quotation : CanonicalEmptyQuoteRoot fixture source canonical.quote := by
  obtain ⟨calculation⟩ := erase.exact
  obtain ⟨_, accepted, before⟩ := (competing.toEquality (checkedWithNameAliasRules_sound fixture)).symm.transport
    calculation.sourceAt
  have bareGoal : inferredExpected calculation.after.inferredMember = goal :=
    congrArg (fun r : SurfaceReading scope => inferredExpected r.inferredMember) (sameReading calculation.targetAt bareAt)
  have exactGoal := (congrArg inferredExpected before.symm).trans
    ((congrArg inferredExpected calculation.reads).trans bareGoal)
  exact .quote canonical (canonical.presentation.emptyFaceRoot accepted exactGoal) (.inr (by decide : 3 < 4))

/-- Both arms fire on actually checked source syntax. The tied
cuts use two versus one ordinary source declarations, so the script
quotient does not already equate them. Deleting the checked outer
identity ascription lets both arms reach the bare two-binder cut. -/
theorem actual_different_cut_sources_join :
    CanonicalEmptyQuoteRoot fixture source canonical.quote ∧
      canonicalMultipleCheckedEmpty fixture (scriptClass source) (scriptClass target) ∧
      canonical.quote.ascribedCutSourceTermCount = some 1 ∧ target.ascribedCutSourceTermCount = some 2 ∧
      canonical.quote.visibleNames = target.visibleNames ∧ canonical.quote.lexRank = target.lexRank ∧
      ¬ ScriptEquivalent canonical.quote target ∧
      ¬ QuotientScriptStep (lexWitnessedEmptyCompactionRules fixture) (scriptClass canonical.quote) (scriptClass target) ∧
      ReductionJoin (lexCompactCanonicalCheckedEmpty fixture) (scriptClass canonical.quote) (scriptClass target) := by
  have step := competing.checkedNames_into_canonicalMultipleEmpty (Nat.le_refl _)
  refine ⟨quotation, step, rfl, rfl, rfl, rfl, ?_, no_lexCompaction_at_equal_rank rfl,
    quotation.variableCut_join_after_identity_erasure closure (0 : Fin 2) step erase⟩
  intro scripts
  have counts := scripts.ascribedCutSourceTermCount_eq
  change some 1 = some 2 at counts
  cases counts

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.DifferentSourceQuoteExample
