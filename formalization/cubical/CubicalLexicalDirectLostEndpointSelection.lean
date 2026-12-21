import CubicalLexicalDirectLostEndpointReplay
import CubicalLexicalDirectFinitePrincipalRoots

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open BoundSides (Dimension)
open DependentPaths (endpointSite)
open Lexical (SubstitutionContext)
open SimpleFunctions (ReductionPath ReductionJoin)

variable {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
variable {decls : VariableDeclarations scope} {host : Host}

/-- The scoped program data to try at a bare dimension cut. No typing,
conversion, or boundary proof is supplied by the catalogue. The source
equation only identifies the actual written cut and its line. -/
structure LostEndpointProposal (source : CutSource scope decls) where
  position : Dimension scope.dimensionCount
  line : CutSource scope.dimension decls.dimensionExtension
  sourceEq : source = .cut (SubstitutionContext.singleDimension decls position) line
  family : Expr .formation count (scope.dimensionCount + 1)
  lowerName : Nat
  upperName : Nat
  side : Bool
  writtenType : Expr .formation count scope.dimensionCount

namespace LostEndpointProposal

variable {source : CutSource scope decls} (proposal : LostEndpointProposal source)

private def retainsAscription (term : CutSource scope decls) : Bool :=
  match term with
  | .ascribeBuilt _ _ => true
  | _ => false

private theorem retainsAscription_false {term : CutSource scope decls} :
    retainsAscription term = false ↔ ∀ code body, term ≠ .ascribeBuilt code body := by
  cases term <;> simp [retainsAscription]

theorem selectedErasure (profile : PrincipalSelectionProfile host)
    {written : Expr .formation count scope.dimensionCount} {body target : CutSource scope decls}
    (selected : profile.selectedAscriptionRules.moves (.ascribeBuilt written body) target) :
    target = body ∧ IdentityAscriptionRoot host (.ascribeBuilt written body) body := by
  rcases profile.selectedAscription_moves_iff.mp selected with principal | prior
  · cases profile.selected_principal principal
  · rcases prior with (erase | code) | exposure
    · cases erase
      exact ⟨rfl, .erase ‹_› ‹_› ‹_›⟩
    · cases code
    · cases exposure

private def erasedAt (profile : PrincipalSelectionProfile host)
    (written : Expr .formation count scope.dimensionCount) (body : CutSource scope decls) :
    Option (PLift (IdentityAscriptionRoot host (.ascribeBuilt written body) body)) :=
  (profile.selectedAscriptionSelector.next (.ascribeBuilt written body)).map fun selected =>
    ⟨(selectedErasure profile selected.property).2⟩

private theorem erasedAt_complete (profile : PrincipalSelectionProfile host)
    {written : Expr .formation count scope.dimensionCount} {body : CutSource scope decls}
    (erase : IdentityAscriptionRoot host (.ascribeBuilt written body) body) :
    erasedAt profile written body = some ⟨erase⟩ := by
  unfold erasedAt
  cases found : profile.selectedAscriptionSelector.next (.ascribeBuilt written body) with
  | none =>
    exact (profile.selectedAscriptionSelector.exhausted _ found _ (profile.selectedAscription_moves_iff.mpr
      (.inr (.inl (.inl erase))))).elim
  | some _ => rfl

private def actualEndpointAt (profile : PrincipalSelectionProfile host)
    (written : Expr .formation count scope.dimensionCount) (goal : ExpectedType context) :
    Option (PLift (Forms host scope decls written ⟨goal, none⟩)) :=
  match profile.kan.tests.checkAnnotation scope decls written goal with
  | some ⟨none, formed⟩ => some ⟨formed⟩
  | _ => none

private theorem actualEndpointAt_complete (profile : PrincipalSelectionProfile host)
    {written : Expr .formation count scope.dimensionCount} {goal : ExpectedType context}
    (formed : Forms host scope decls written ⟨goal, none⟩) :
    actualEndpointAt profile written goal = some ⟨formed⟩ := by
  unfold actualEndpointAt
  rw [profile.kan.tests.checkAnnotation_complete (⟨none, formed⟩ : AnnotationAt host scope decls written goal)]

private def label : Nat := if proposal.side then proposal.upperName else proposal.lowerName

/-- The finite attempt reruns both endpoint checks, the actual Path
boundary and geometry checks, the written endpoint type and the
registry's identity query for erasing the proposed line annotation. -/
def check (profile : PrincipalSelectionProfile host) :
    Option {target : CutSource scope decls // LostNamedEndpointRoot profile source target} :=
  match profile.kan.generators scope with
  | none => none
  | some generators =>
    if endpoint : endpointTest generators (WrittenPosition.ofScoped scope proposal.position) proposal.side = true then
      if lost : retainsAscription proposal.line = false then
        match checkDeclaredPath host proposal.family (.name proposal.lowerName) (.name proposal.upperName) proposal.line with
        | none => none
        | some checked =>
          let expected : ExpectedType context :=
            ⟨_, .pull checked.ambient.expected.form (endpointSite context proposal.side)⟩
          match actualEndpointAt profile proposal.writtenType expected, erasedAt profile proposal.family proposal.line with
          | some typeAt, some erase =>
            let atEnd := (endpointTest_exact generators _ _).mp endpoint
            let found := checkedDeclaredPathFork checked.familyAt checked.lowAt checked.highAt checked.bodyAt checked.boundary
              proposal.position proposal.side atEnd typeAt.down
            let cut := SubstitutionContext.singleDimension decls proposal.position
            let beta := CutSource.cut cut (.ascribeBuilt proposal.family proposal.line)
            have selected : profile.selectedAscriptionAliasRules.moves
                (.ascribeBuilt proposal.family proposal.line) proposal.line :=
              .inl (.inl (profile.selectedAscription_moves_iff.mpr (.inr (.inl (.inl erase.down)))))
            have selectedName :
                (if proposal.side then (.name proposal.upperName : CutSource scope decls) else .name proposal.lowerName) =
                  .name proposal.label := by
              simp only [label]
              split <;> rfl
            let fork : CheckedEndpointFork host beta (.ascribeBuilt proposal.writtenType (.name proposal.label)) :=
              ⟨proposal.family, .name proposal.lowerName, .name proposal.upperName, proposal.line, proposal.position,
                found.betaStep, (congrArg (CutSource.ascribeBuilt proposal.writtenType) selectedName) ▸ found.endpointStep,
                rfl, ⟨_, _, rfl⟩⟩
            let entry : EndpointSpelling host beta expected :=
              ⟨proposal.writtenType, ⟨proposal.label, beta, fork, .refl _⟩, ⟨none, typeAt.down⟩⟩
            let reduced := profile.normalizeSelectedAscription entry.term
            have bodyPath : ContextSteps profile.selectedAscriptionAliasRules entry.term reduced.normal :=
              reduced.path.lift id fun step => .single (step.weakenRoots (nextRule := profile.selectedAscriptionAliasRules)
                (fun root => .inl (.inl root)))
            have betaPath : ContextSteps profile.selectedAscriptionAliasRules entry.endpoint.fromBeta
                (.cut (SubstitutionContext.singleDimension decls entry.endpoint.fork.position) proposal.line) :=
              .single (ContextStep.cut cut (.root selected))
            have replayed : LostNamedEndpointRoot profile (.cut cut proposal.line) reduced.normal :=
              .replay entry proposal.line betaPath (retainsAscription_false.mp lost)
                (profile.covered_named_endpoint_reduces (.original entry) bodyPath)
            some ⟨reduced.normal,
              (congrArg (fun before => LostNamedEndpointRoot profile before reduced.normal) proposal.sourceEq).mpr replayed⟩
          | _, _ => none
      else none
    else none

/-- A listed proposal is admissible when the exact host tests and the
actual declared Path and line erasure supply their usual premises. -/
def Eligible (profile : PrincipalSelectionProfile host) : Prop :=
  (∃ generators : FiniteGenerators context, profile.kan.generators scope = some generators) ∧
  Geometry.AtEndpoint (WrittenPosition.ofScoped scope proposal.position) proposal.side ∧
  (∀ code body, proposal.line ≠ .ascribeBuilt code body) ∧
  (∃ checked : CheckedDeclaredPath host proposal.family (.name (decls := decls) proposal.lowerName)
      (.name proposal.upperName) proposal.line,
    Forms host scope decls proposal.writtenType
      ⟨⟨_, .pull checked.ambient.expected.form (endpointSite context proposal.side)⟩, none⟩) ∧
  IdentityAscriptionRoot host (.ascribeBuilt proposal.family proposal.line) proposal.line

theorem check_present (profile : PrincipalSelectionProfile host) (eligible : proposal.Eligible profile) :
    (proposal.check profile).isSome = true := by
  obtain ⟨⟨generators, available⟩, atEnd, naked, ⟨checked, formed⟩, erase⟩ := eligible
  have geometry := (endpointTest_exact generators (WrittenPosition.ofScoped scope proposal.position) proposal.side).mpr atEnd
  have lost := retainsAscription_false.mpr naked
  simp only [check, available, dite_eq_left geometry, dite_eq_left lost, checkDeclaredPath_complete checked,
    actualEndpointAt_complete profile formed, erasedAt_complete profile erase, Option.isSome_some]

theorem check_present_iff (profile : PrincipalSelectionProfile host) :
    (proposal.check profile).isSome = true ↔ proposal.Eligible profile := by
  refine ⟨?_, proposal.check_present profile⟩
  intro present
  cases available : profile.kan.generators scope with
  | none => simp [check, available] at present
  | some generators =>
    by_cases geometry : endpointTest generators (WrittenPosition.ofScoped scope proposal.position) proposal.side = true
    · by_cases lost : retainsAscription proposal.line = false
      · cases declared : checkDeclaredPath host proposal.family (.name (decls := decls) proposal.lowerName)
            (.name proposal.upperName) proposal.line with
        | none => simp [check, available, geometry, lost, declared] at present
        | some checked =>
          let goal : ExpectedType context :=
            ⟨_, .pull checked.ambient.expected.form (endpointSite context proposal.side)⟩
          cases formed : actualEndpointAt profile proposal.writtenType goal with
          | none =>
            simp only [check, available, dite_eq_left geometry, dite_eq_left lost, declared] at present
            rw [formed] at present
            cases present
          | some checkedType =>
            cases erases : erasedAt profile proposal.family proposal.line with
            | none => simp [check, available, geometry, lost, declared, erases] at present
            | some erase =>
              exact ⟨⟨generators, available⟩,
                (endpointTest_exact generators _ _).mp geometry, retainsAscription_false.mp lost,
                ⟨checked, checkedType.down⟩, erase.down⟩
      · simp [check, available, geometry, lost] at present
    · simp [check, available, geometry] at present

end LostEndpointProposal

/-- Each candidate list is specific to the actual dependent scope of
the visited term. Entries supply written data and a cut-shape equation. -/
abbrev LostEndpointCatalogue :=
  ∀ {context : Presheaf.{0}} {n : Nat} {scope : Telescope context n}
    {decls : VariableDeclarations scope} (source : CutSource scope decls), List (LostEndpointProposal source)

namespace LostEndpointCatalogue

variable (catalogue : LostEndpointCatalogue) (profile : PrincipalSelectionProfile host)

def recoveredRules : RootRelation := ⟨fun first next =>
  ∃ proposal ∈ catalogue first, ∃ result, proposal.check profile = some result ∧ result.val = next⟩

theorem recovered_sound {first next : CutSource scope decls}
    (move : (catalogue.recoveredRules profile).moves first next) : LostNamedEndpointRoot profile first next := by
  obtain ⟨_, _, result, _, rfl⟩ := move
  exact result.property

def recoveredSelector : RootSelector (catalogue.recoveredRules profile) where
  next first := (catalogue first).attach.findSome? fun row =>
    (row.val.check profile).attach.map fun tested =>
      ⟨tested.val.val, ⟨row.val, row.property, tested.val, tested.property, rfl⟩⟩
  exhausted first rejected next move := by
    obtain ⟨proposal, listed, result, checked, _⟩ := move
    have failed := List.findSome?_eq_none_iff.mp rejected ⟨proposal, listed⟩ (List.mem_attach _ _)
    rw [Option.attach_eq_some _ ⟨result, checked⟩] at failed
    cases failed

theorem recovered_next_present {first : CutSource scope decls} {proposal : LostEndpointProposal first}
    (listed : proposal ∈ catalogue first) (eligible : proposal.Eligible profile) :
    ((catalogue.recoveredSelector profile).next first).isSome = true := by
  obtain ⟨result, tested⟩ := Option.isSome_iff_exists.mp (proposal.check_present profile eligible)
  cases selected : (catalogue.recoveredSelector profile).next first with
  | some => rfl
  | none => exact ((catalogue.recoveredSelector profile).exhausted first selected result.val
      ⟨proposal, listed, result, tested, rfl⟩).elim

def contextualRules : RootRelation :=
  ⟨fun first next => profile.selectedAscriptionRules.moves first next ∨
    (catalogue.recoveredRules profile).moves first next⟩

def contextualSelector : RootSelector (catalogue.contextualRules profile) where
  next first :=
    ((profile.selectedAscriptionSelector.next first).map fun found => ⟨found.val, .inl found.property⟩).orElse fun _ =>
      ((catalogue.recoveredSelector profile).next first).map fun found => ⟨found.val, .inr found.property⟩
  exhausted first rejected next move := by
    cases selected : profile.selectedAscriptionSelector.next first with
    | some found => simp [selected] at rejected
    | none =>
      have missing : (catalogue.recoveredSelector profile).next first = none := by simpa [selected] using rejected
      exact move.elim (profile.selectedAscriptionSelector.exhausted first selected next)
        ((catalogue.recoveredSelector profile).exhausted first missing next)

theorem contextual_mapped {first next : CutSource scope decls}
    (step : ContextStep (catalogue.contextualRules profile) first next) :
    ContextStep profile.withLostNamedEndpoints first next := by
  refine step.weakenRoots (nextRule := profile.withLostNamedEndpoints) ?_
  intro _ _ _ _ _ _ root
  rcases root with selected | recovered
  · exact .inl (.inl (.inl (.inl selected)))
  · exact .inr (catalogue.recovered_sound profile recovered)

theorem contextual_stronglyNormalizing :
    WellFounded (fun next first : CutSource scope decls => ContextStep (catalogue.contextualRules profile) first next) :=
  Subrelation.wf (fun move => catalogue.contextual_mapped profile move) profile.lostNamedEndpoints_stronglyNormalizing

/-- Run the principal/ascription and recovered endpoint steps under
all actual contextual frames, including whole ordered Kan walls. -/
def normalize (written : CutSource scope decls) : FinishedReduction (catalogue.contextualRules profile) written :=
  (catalogue.contextual_stronglyNormalizing (scope := scope) (decls := decls) profile).fix
    (C := fun term => FinishedReduction (catalogue.contextualRules profile) term)
    (fun term descend =>
      match found : (catalogue.contextualSelector profile).locate term with
      | none => ⟨term, .refl _, ((catalogue.contextualSelector profile).locate_none_iff term).mp found⟩
      | some next =>
        let rest := descend next.val next.property
        ⟨rest.normal, .more next.property rest.path, rest.terminal⟩) written

theorem normalize_observe (written : CutSource scope decls) :
    observe host (catalogue.normalize profile written).normal = observe host written := by
  have native := (catalogue.normalize profile written).path.lift id
    (fun step => .single (catalogue.contextual_mapped profile step))
  exact ((ContextSteps.toEquality native profile.lostNamedEndpoints_sound).observe_eq).symm

theorem normalize_rechecks {written : CutSource scope decls} {reading : SurfaceReading scope}
    (checked : Derives host written reading) :
    ∃ result, Derives host (catalogue.normalize profile written).normal result ∧
      reading.inferredMember = result.inferredMember := by
  have native := (catalogue.normalize profile written).path.lift id
    (fun step => .single (catalogue.contextual_mapped profile step))
  exact (ContextSteps.toEquality native profile.lostNamedEndpoints_sound).transport checked

end LostEndpointCatalogue

namespace LostNamedEndpointRoot

variable {profile : PrincipalSelectionProfile host}

private structure Recovery (profile : PrincipalSelectionProfile host) (source target : CutSource scope decls) where
  beta : CutSource scope decls
  goal : ExpectedType context
  entry : EndpointSpelling host beta goal
  covered : CoveredNamedEndpoint host beta goal target
  converted : ScriptClassConversion profile.withOuterEndpointRepairs (scriptClass beta) (scriptClass source)
  reading : SurfaceReading scope
  checked : Derives host source reading
  expected : inferredExpected reading.inferredMember = goal

private theorem class_reverse {rule : RootRelation} {first next : ScriptClass scope decls}
    (path : ScriptClassConversion rule first next) : ScriptClassConversion rule next first := by
  induction path with
  | refl => exact .refl _
  | more move _ later => exact later.trans (.single (move.elim Or.inr Or.inl))

private theorem recover {source target : CutSource scope decls} (step : LostNamedEndpointRoot profile source target) :
    Nonempty (Recovery profile source target) := by
  cases step with
  | @replay c n s ds beta target goal entry line reduced _ covered =>
    obtain ⟨old⟩ := entry.endpoint.fork.exact
    obtain ⟨raw, selected, operandAt, selectedAt⟩ := Derives.ascribed_operand entry.annotation.accepts old.targetAt
    have targetAgreement := congrArg SurfaceReading.inferredMember
      (sameReading old.targetAt (.ascribeBuilt entry.annotation.accepts operandAt selectedAt))
    have goalBefore : inferredExpected old.before.inferredMember = goal := by
      rw [old.reads, targetAgreement, SurfaceReading.ofDecorated_inferredMember, SurfaceAt.literalReading]
      rfl
    obtain ⟨now, actual, left⟩ := (reduced.toEquality profile.selectedAscriptionAlias_sound).transport old.sourceAt
    have read := (congrArg inferredExpected left).symm.trans goalBefore
    have lifted : ScriptClassConversion profile.withOuterEndpointRepairs (scriptClass entry.endpoint.fromBeta)
        (scriptClass (.cut (SubstitutionContext.singleDimension ds entry.endpoint.fork.position) line)) :=
      reduced.lift scriptClass (fun step => .single (.inl
        ⟨_, _, step.weakenRoots (nextRule := profile.withOuterEndpointRepairs) Or.inl, rfl, rfl⟩))
    have scripts := Quotient.sound (s := scriptSetoid s ds) entry.endpoint.scripts
    change scriptClass entry.endpoint.fromBeta = scriptClass beta at scripts
    exact ⟨⟨beta, goal, entry, covered, scripts ▸ lifted, now, actual, read⟩⟩

/-- If independent checked proposals repair a single bare cut,
the machine checks induce the same exact goal and connect the two
recovered beta sites through their common source. Their targets
therefore join by the existing literal canonical-endpoint rules. -/
theorem same_source_join {source first next : CutSource scope decls}
    (left : LostNamedEndpointRoot profile source first) (right : LostNamedEndpointRoot profile source next)
    (tests : AscriptionGoalTests host) :
    ReductionJoin (ContextStep profile.withCanonicalEndpointMerges) first next := by
  obtain ⟨left⟩ := left.recover
  obtain ⟨right⟩ := right.recover
  have goalSame : right.goal = left.goal := right.expected.symm.trans
    ((congrArg (fun reading => inferredExpected reading.inferredMember)
      (sameReading right.checked left.checked)).trans left.expected)
  have compatible := right.converted.trans (class_reverse left.converted)
  have covered : CoveredNamedEndpoint host right.beta left.goal next :=
    (congrArg (fun goal => CoveredNamedEndpoint host right.beta goal next) goalSame).mp right.covered
  exact left.covered.join (covered.transfer profile left.entry compatible) profile left.entry (tests decls left.goal)

/-- An independently checked named annotation of the same complete
reading can be made a genuine endpoint of the recovered beta fork. -/
theorem join_same_checked_name {source next : CutSource scope decls}
    (move : LostNamedEndpointRoot profile source next)
    {written : Expr .formation count scope.dimensionCount} {label : Nat} {goal : ExpectedType context}
    (formed : Forms host scope decls written ⟨goal, none⟩)
    {sourceRead namedRead : SurfaceReading scope}
    (sourceAt : Derives host source sourceRead)
    (namedAt : Derives host (.ascribeBuilt (decls := decls) written (.name label)) namedRead)
    (sameReadingAt : sourceRead.inferredMember = namedRead.inferredMember)
    (tests : AscriptionGoalTests host) :
    ReductionJoin (ContextStep profile.withCanonicalEndpointMerges) (.ascribeBuilt written (.name label)) next := by
  cases move with
  | @replay c n s ds beta target originalGoal entry line reduced _ covered =>
    obtain ⟨fork⟩ := entry.endpoint.fork.exact
    obtain ⟨reached, afterBeta, betaReads⟩ := (reduced.toEquality profile.selectedAscriptionAlias_sound).transport fork.sourceAt
    have agrees := (congrArg SurfaceReading.inferredMember (sameReading afterBeta sourceAt)).trans sameReadingAt
    have originalReads : fork.after.inferredMember = namedRead.inferredMember :=
      fork.reads.symm.trans (betaReads.trans agrees)
    obtain ⟨replacement⟩ := entry.endpoint.fork.transfer_endpoint formed fork.targetAt namedAt originalReads
    obtain ⟨_, selected, namedBody, namedConversion⟩ := Derives.ascribed_operand formed namedAt
    obtain ⟨_, original, originalBody, originalConversion⟩ :=
      Derives.ascribed_operand entry.annotation.accepts fork.targetAt
    have namedLiteral := (congrArg SurfaceReading.inferredMember
      (sameReading namedAt (.ascribeBuilt formed namedBody namedConversion))).trans selected.literalReading
    have originalLiteral := (congrArg SurfaceReading.inferredMember
      (sameReading fork.targetAt (.ascribeBuilt entry.annotation.accepts originalBody originalConversion))).trans
        original.literalReading
    have exactGoal : goal = originalGoal := congrArg inferredExpected
      (namedLiteral.symm.trans (originalReads.symm.trans originalLiteral))
    cases exactGoal
    let other : EndpointSpelling host beta originalGoal :=
      ⟨written, ⟨label, entry.endpoint.fromBeta, replacement, entry.endpoint.scripts⟩, ⟨none, formed⟩⟩
    exact (CoveredNamedEndpoint.original other).join covered profile entry (tests ds originalGoal)

end LostNamedEndpointRoot

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource
