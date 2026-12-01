import CubicalLexicalDirectSelectedPrincipal
import CubicalLexicalDirectIdentityAscriptionPeaks

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open CutBoundary (PrincipalComputation)
open FormationCompiler (Derivation)
open ScheduledRussellProducts (Small)
open SimpleFunctions (ReductionJoin ReductionPath)

variable {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
variable {decls : VariableDeclarations scope} {host : Host} {base : RootRelation}

/-- The canonical direction from the literal decoded type to the
constructor-sensitive type used in the ordinary check. -/
def decodedToFormed (read : Reading context) : FibrantIso read.asType.type read.formed.expected.type :=
  cast (congrArg (FibrantIso read.asType.type) read.decodes) (FibrantIso.identity read.asType.type)

/-- Reuse a chosen conversion with its target literally decoded. -/
def decodedTarget (read : Reading context) {source : Small context}
    (iso : FibrantIso source read.formed.expected.type) : FibrantIso source read.asType.type :=
  cast (congrArg (FibrantIso source) read.decodes.symm) iso

theorem decodedTarget_member (read : Reading context) {source : Small context}
    (iso : FibrantIso source read.formed.expected.type) (body : Section source) :
    cast (congrArg Section read.decodes.symm) (convert iso body) = convert (decodedTarget read iso) body := by
  rcases read with ⟨code, ⟨⟨carrier, form⟩, metadata⟩, decoded⟩
  cases decoded
  rfl

theorem decodedTarget_roundtrip (read : Reading context) :
    decodedTarget read (decodedToFormed read) = FibrantIso.identity read.asType.type := by
  rcases read with ⟨code, ⟨⟨carrier, form⟩, metadata⟩, decoded⟩
  cases decoded
  rfl

/-- Erase the outer code ascription when its argument already has
the exact decoded formation and the actual host query gives the
canonical conversion to the checking presentation. -/
inductive IdentityCodeAscriptionRoot (host : Host) : {c : Presheaf.{0}} → {n : Nat} →
    {s : Telescope c n} → {ds : VariableDeclarations s} → CutSource s ds → CutSource s ds → Prop
  | erase {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {ds : VariableDeclarations s}
      {written : Expr .code n s.dimensionCount} {code : Reading c}
      {body : CutSource s ds} {atDecoded : SurfaceAt s code.asType.form}
      (formed : Forms host s ds written code)
      (checked : Derives host body (.ofDecorated atDecoded.term))
      (chosen : host.lexical.conversions.query atDecoded.term.read.formation code.formed.expected.form =
        some (decodedToFormed code)) :
      IdentityCodeAscriptionRoot host (.ascribeBuiltCode written body) body

theorem IdentityCodeAscriptionRoot.exact {first next : CutSource scope decls}
    (erase : IdentityCodeAscriptionRoot host first next) : Nonempty (PrincipalComputation host first next) := by
  cases erase with
  | erase formed checked chosen =>
    rename_i written code atDecoded
    let used : SurfaceAt scope code.formed.expected.form :=
      ⟨_, .convert code.formed.expected.form (decodedToFormed code) atDecoded.term, rfl⟩
    have offers : (SurfaceReading.ofDecorated atDecoded.term).coerce host.lexical.conversions code.formed.expected.form =
        some used :=
      ((SurfaceReading.ofDecorated atDecoded.term).coerce_exact _ _ used).mpr ⟨_, chosen, rfl⟩
    have returns : (code.atDecodedFormation used).member = atDecoded.member := by
      rw [code.atDecodedFormation_member]
      change cast (congrArg Section code.decodes.symm) (convert (decodedToFormed code) atDecoded.member) = _
      rw [decodedTarget_member, decodedTarget_roundtrip]
      rfl
    have exactRead := (SurfaceAt.literalReading (code.atDecodedFormation used)).trans
      ((congrArg (fun member => InferredMember.mk _ member code.asType.form) returns).trans
        (SurfaceAt.literalReading atDecoded).symm)
    exact ⟨⟨_, _, .ascribeBuiltCode formed checked offers, checked, exactRead⟩⟩

theorem IdentityCodeAscriptionRoot.toEquality {first next : CutSource scope decls}
    (erase : IdentityCodeAscriptionRoot host first next) : ContextualEquality host first next := by
  obtain ⟨checked⟩ := erase.exact
  exact .principal checked

private theorem recheckedAt {type : Small context} {form : Derivation context type}
    (first : SurfaceAt scope form) (after : SurfaceReading scope)
    (same : (SurfaceReading.ofDecorated first.term).inferredMember = after.inferredMember) :
    ∃ next : SurfaceAt scope form, after = .ofDecorated next.term ∧
      first.term.read.formation = next.term.read.formation := by
  cases after with
  | mk nextType member term =>
    have carriers : type = nextType := congrArg InferredMember.type same
    subst nextType
    have formEq : first.term.read.formation = term.read.formation :=
      eq_of_heq ((InferredMember.mk.injEq ..).mp same).2.2
    exact ⟨⟨member, term, formEq.symm.trans first.formation⟩, rfl, formEq⟩

/-- Preserve the actual code-erasure test after a sound operand
step or path. The selected registry query is unchanged. -/
theorem IdentityCodeAscriptionRoot.replay_body
    {written : Expr .code count scope.dimensionCount} {first next : CutSource scope decls}
    (erase : IdentityCodeAscriptionRoot host (.ascribeBuiltCode written first) first)
    (body : ContextualEquality host first next) :
    IdentityCodeAscriptionRoot host (.ascribeBuiltCode written next) next := by
  cases erase with
  | erase formed checked chosen =>
    obtain ⟨read, accepted, exactRead⟩ := body.transport checked
    obtain ⟨next, rfl, same⟩ := recheckedAt _ read exactRead
    exact .erase formed accepted (by rw [← same]; exact chosen)

def identityAscriptionRules (host : Host) : RootRelation :=
  ⟨fun first next => IdentityAscriptionRoot host first next ∨ IdentityCodeAscriptionRoot host first next⟩

theorem identityAscriptionRules_sound (host : Host) : RootSound (identityAscriptionRules host) host := by
  intro _ _ _ _ _ _ move
  rcases move with type | code
  · exact withIdentityAscriptions_sound (prior := principalRules_sound host) (.inr type)
  · exact code.toEquality

theorem identityAscriptionRules_decreases (host : Host) : RootDecreasing (identityAscriptionRules host) := by
  intro _ _ _ _ _ _ move
  rcases move with type | code
  · exact type.decreases
  · cases code
    exact Nat.lt_succ_self _

/-- Even in a larger sound base, a code erasure commutes with every
finite actual body path. -/
theorem IdentityCodeAscriptionRoot.join_body
    {written : Expr .code count scope.dimensionCount} {first next : CutSource scope decls}
    (erase : IdentityCodeAscriptionRoot host (.ascribeBuiltCode written first) first)
    (sound : RootSound base host)
    (includes : ∀ {source target : CutSource scope decls}, IdentityCodeAscriptionRoot host source target → base.moves source target)
    (path : ContextSteps base first next) :
    ReductionJoin (ContextStep base) first (.ascribeBuiltCode written next) :=
  ⟨next, path, .single (.root (includes (erase.replay_body (path.toEquality sound))))⟩

theorem identityAscriptionRules_rootPeaks (host : Host) : RootContextPeaks (identityAscriptionRules host) := by
  intro _ _ _ _ _ _ _ first competing
  rcases first with type | code
  · cases type with
    | erase formed checked chosen =>
      cases competing with
      | root next =>
        rcases next with next | impossible
        · cases next
          exact ReductionJoin.refl _ _
        · cases impossible
      | ascribeBuilt _ step =>
        exact (IdentityAscriptionRoot.erase formed checked chosen).child_join
          (identityAscriptionRules_sound host) (fun move => .inl move) (.single step)
  · cases code with
    | erase formed checked chosen =>
      cases competing with
      | root next =>
        rcases next with impossible | next
        · cases impossible
        · cases next
          exact ReductionJoin.refl _ _
      | ascribeBuiltCode _ step =>
        exact (IdentityCodeAscriptionRoot.erase formed checked chosen).join_body
          (identityAscriptionRules_sound host) (fun move => .inr move) (.single step)

/-- The contextual union of literal type and code identity
erasures is terminating and confluent. -/
theorem identityAscriptionRules_confluent (host : Host) {source first next : CutSource scope decls}
    (left : ContextSteps (identityAscriptionRules host) source first)
    (right : ContextSteps (identityAscriptionRules host) source next) :
    ReductionJoin (ContextStep (identityAscriptionRules host)) first next :=
  ContextSteps.confluent_of_rootPeaks (identityAscriptionRules_rootPeaks host)
    (ContextStep.stronglyNormalizing (identityAscriptionRules_decreases host)) left right

/-- Expose the decoded type annotation only when the actual second
lookup selects the decoded target of the original offered map. -/
inductive CodeAscriptionExposureRoot (host : Host) : {c : Presheaf.{0}} → {n : Nat} →
    {s : Telescope c n} → {ds : VariableDeclarations s} → CutSource s ds → CutSource s ds → Prop
  | expose {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {ds : VariableDeclarations s}
      {written : Expr .code n s.dimensionCount} {code : Reading c}
      {body : CutSource s ds} {raw : SurfaceReading s} {iso : FibrantIso raw.type code.formed.expected.type}
      (formed : Forms host s ds written code)
      (checked : Derives host body raw)
      (original : host.lexical.conversions.query raw.formation code.formed.expected.form = some iso)
      (exposed : host.lexical.conversions.query raw.formation code.asType.form = some (decodedTarget code iso)) :
      CodeAscriptionExposureRoot host (.ascribeBuiltCode written body) (.ascribeBuilt (.decode written) body)

theorem CodeAscriptionExposureRoot.exact {first next : CutSource scope decls}
    (move : CodeAscriptionExposureRoot host first next) : Nonempty (PrincipalComputation host first next) := by
  cases move with
  | expose formed bodyAt offered decodedOffer =>
    rename_i written code body raw iso
    let checked : SurfaceAt scope code.formed.expected.form :=
      ⟨_, .convert code.formed.expected.form iso raw.term, rfl⟩
    let direct : SurfaceAt scope code.asType.form :=
      ⟨_, .convert code.asType.form (decodedTarget code iso) raw.term, rfl⟩
    have sourceSelected : raw.coerce host.lexical.conversions code.formed.expected.form = some checked :=
      (raw.coerce_exact _ _ checked).mpr ⟨_, offered, rfl⟩
    have targetSelected : raw.coerce host.lexical.conversions code.asType.form = some direct :=
      (raw.coerce_exact _ _ direct).mpr ⟨_, decodedOffer, rfl⟩
    have members : (code.atDecodedFormation checked).member = direct.member := by
      rw [code.atDecodedFormation_member]
      exact decodedTarget_member code iso raw.member
    have same := (SurfaceAt.literalReading (code.atDecodedFormation checked)).trans
      ((congrArg (fun member => InferredMember.mk _ member code.asType.form) members).trans
        (SurfaceAt.literalReading direct).symm)
    exact ⟨⟨_, _, .ascribeBuiltCode formed bodyAt sourceSelected,
      .ascribeBuilt (.decode formed) bodyAt targetSelected, same⟩⟩

theorem CodeAscriptionExposureRoot.toEquality {first next : CutSource scope decls}
    (step : CodeAscriptionExposureRoot host first next) : ContextualEquality host first next := by
  obtain ⟨checked⟩ := step.exact
  exact .principal checked

/-- Exact transport of the child keeps both selected conversions,
including the second lookup at the literal decoding. -/
theorem CodeAscriptionExposureRoot.replay_body
    {written : Expr .code count scope.dimensionCount} {first next : CutSource scope decls}
    (move : CodeAscriptionExposureRoot host (.ascribeBuiltCode written first) (.ascribeBuilt (.decode written) first))
    (body : ContextualEquality host first next) :
    CodeAscriptionExposureRoot host (.ascribeBuiltCode written next) (.ascribeBuilt (.decode written) next) := by
  cases move with
  | expose formed accepted offered decodedOffer =>
    rename_i code raw iso
    obtain ⟨after, checked, exactRead⟩ := body.transport accepted
    cases after with
    | mk nextType nextMember nextTerm =>
      have types : raw.type = nextType := congrArg InferredMember.type exactRead
      subst nextType
      have sameForm : raw.formation = nextTerm.read.formation :=
        eq_of_heq ((InferredMember.mk.injEq ..).mp exactRead).2.2
      refine .expose (raw := ⟨raw.type, nextMember, nextTerm⟩) (iso := iso) formed checked ?_ ?_
      · change host.lexical.conversions.query nextTerm.read.formation code.formed.expected.form = some iso
        rw [← sameForm]
        exact offered
      · change host.lexical.conversions.query nextTerm.read.formation code.asType.form = some (decodedTarget code iso)
        rw [← sameForm]
        exact decodedOffer

/-- A code identity erasure and a simultaneous exposure join
literally at the original operand by ordinary type erasure. -/
theorem IdentityCodeAscriptionRoot.afterExposure {source body exposed : CutSource scope decls}
    (erase : IdentityCodeAscriptionRoot host source body)
    (exposure : CodeAscriptionExposureRoot host source exposed) :
    IdentityAscriptionRoot host exposed body := by
  cases erase with
  | erase formed checked selected =>
    cases exposure with
    | expose nextForm nextAt query directQuery =>
      have codeEq := Option.some.inj (formed.accepts.symm.trans nextForm.accepts)
      cases codeEq
      have rawEq := sameReading checked nextAt
      cases rawEq
      have isoEq := Option.some.inj (selected.symm.trans query)
      rename_i written code atDecoded iso
      have identity : decodedTarget code iso = FibrantIso.identity code.asType.type :=
        (congrArg (fun selected => decodedTarget code selected) isoEq.symm).trans (decodedTarget_roundtrip code)
      exact .erase (.decode formed) checked (directQuery.trans (congrArg some identity))

def withCodeExposure (host : Host) (base : RootRelation) : RootRelation :=
  ⟨fun first next => base.moves first next ∨ CodeAscriptionExposureRoot host first next⟩

theorem withCodeExposure_sound (sound : RootSound base host) : RootSound (withCodeExposure host base) host :=
  fun move => move.elim sound CodeAscriptionExposureRoot.toEquality

/-- This optional code erasure only fires together with an actual
exposure witness, so it is a shortcut of the old directed rules. -/
def withExposedCodeErasure (host : Host) (base : RootRelation) : RootRelation :=
  ⟨fun first next => base.moves first next ∨
    ∃ exposed, IdentityCodeAscriptionRoot host first next ∧ CodeAscriptionExposureRoot host first exposed⟩

theorem withExposedCodeErasure_conservative (ordinary : IncludesIdentityAscription base host)
    (first next : CutSource scope decls) :
    SourceConversion (withExposedCodeErasure host (withCodeExposure host base)) first next ↔
      SourceConversion (withCodeExposure host base) first next := by
  constructor
  · intro conversion
    apply SourceConversion.convert_via_roots _ conversion
    intro _ _ _ _ _ _ move
    rcases move with original | ⟨_, erase, exposure⟩
    · exact .single (.inl (.root original))
    · exact .more (.inl (.root (.inr exposure))) (.single (.inl (.root (.inl (ordinary (erase.afterExposure exposure))))))
  · intro conversion
    exact SourceConversion.convert_via_roots (targetRule := withExposedCodeErasure host (withCodeExposure host base))
      (fun move => .single (.inl (.root (.inl move)))) conversion

def ascriptionComputationRules (host : Host) : RootRelation :=
  withCodeExposure host (identityAscriptionRules host)

theorem ascriptionComputationRules_sound (host : Host) : RootSound (ascriptionComputationRules host) host :=
  withCodeExposure_sound (identityAscriptionRules_sound host)

private def exposureRules (host : Host) : RootRelation := ⟨CodeAscriptionExposureRoot host⟩

private theorem exposure_contextual_rank {first next : CutSource scope decls}
    (step : ContextStep (exposureRules host) first next) :
    next.reductionWeight = first.reductionWeight ∧ next.quoteShapeCost < first.quoteShapeCost := by
  induction step with
  | root root =>
    cases root
    exact ⟨rfl, Nat.lt_succ_self _⟩
  | @composeWall _ _ _ _ _ family cap guards before after row _ others ih =>
    have same : (fun i => (after i).reductionWeight) = fun i => (before i).reductionWeight := by
      funext i
      by_cases active : i = row
      · subst i
        exact ih.1
      · exact congrArg reductionWeight (others i active).symm
    have smaller := wallWeight_lt_at row ih.2 (fun i different => congrArg quoteShapeCost (others i different))
    simp only [reductionWeight, quoteShapeCost, same, true_and]
    omega
  | _ =>
    rename_i ih
    rcases ih with ⟨same, smaller⟩
    constructor <;> simp only [reductionWeight, quoteShapeCost] <;> omega

theorem withCodeExposure_rank_lt (decreases : RootDecreasing base) {first next : CutSource scope decls}
    (step : ContextStep (withCodeExposure host base) first next) :
    Prod.Lex Nat.lt Nat.lt (next.reductionWeight, next.quoteShapeCost) (first.reductionWeight, first.quoteShapeCost) := by
  rcases ContextStep.splitRootUnion (left := base) (right := exposureRules host) step with retained | expose
  · exact .left _ _ (retained.decreases decreases)
  · obtain ⟨same, smaller⟩ := exposure_contextual_rank expose
    rw [same]
    exact .right _ smaller

theorem withCodeExposure_terminating (decreases : RootDecreasing base) :
    WellFounded (fun next first : CutSource scope decls => ContextStep (withCodeExposure host base) first next) :=
  Subrelation.wf (fun step => withCodeExposure_rank_lt decreases step)
    (InvImage.wf (fun term : CutSource scope decls => (term.reductionWeight, term.quoteShapeCost))
      (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf)

theorem ascriptionComputationRules_terminating (host : Host) :
    WellFounded (fun next first : CutSource scope decls => ContextStep (ascriptionComputationRules host) first next) :=
  withCodeExposure_terminating (identityAscriptionRules_decreases host)

/-- The administrative root joins replay over sound contextual steps.
Only competing root steps at the same source need to be administrative. -/
theorem ascriptionComputation_rootPeak_with {rule : RootRelation}
    (retains : ∀ {c n} {s : Telescope c n} {ds : VariableDeclarations s} {a b : CutSource s ds},
      (ascriptionComputationRules host).moves a b → rule.moves a b)
    (sound : RootSound rule host)
    {source first next : CutSource scope decls}
    (origin : (ascriptionComputationRules host).moves source first)
    (atRoot : ∀ {other}, rule.moves source other → (ascriptionComputationRules host).moves source other)
    (competing : ContextStep rule source next) : ReductionJoin (ContextStep rule) first next := by
  rcases origin with (type | code) | expose
  · cases type with
    | erase formed checked chosen =>
      cases competing with
      | root next =>
        rcases atRoot next with (same | blocked) | blocked
        · cases same
          exact ReductionJoin.refl _ _
        · cases blocked
        · cases blocked
      | ascribeBuilt _ step =>
        exact (IdentityAscriptionRoot.erase formed checked chosen).child_join sound
          (fun edge => retains (.inl (.inl edge))) (.single step)
  · cases code with
    | erase formed checked chosen =>
      cases competing with
      | root next =>
        rcases atRoot next with (blocked | same) | openCode
        · cases blocked
        · cases same
          exact ReductionJoin.refl _ _
        · have join := (IdentityCodeAscriptionRoot.erase formed checked chosen).afterExposure openCode
          exact ⟨_, .refl _, .single (.root (retains (.inl (.inl join))))⟩
      | ascribeBuiltCode _ step =>
        exact (IdentityCodeAscriptionRoot.erase formed checked chosen).join_body sound
          (fun edge => retains (.inl (.inr edge))) (.single step)
  · cases expose with
    | expose formed checked chosen castChoice =>
      cases competing with
      | root next =>
        rcases atRoot next with (blocked | erase) | openCode
        · cases blocked
        · have join := erase.afterExposure (.expose formed checked chosen castChoice)
          exact ⟨_, .single (.root (retains (.inl (.inl join)))), .refl _⟩
        · cases openCode
          exact ReductionJoin.refl _ _
      | ascribeBuiltCode _ step =>
        have moved := (CodeAscriptionExposureRoot.expose formed checked chosen castChoice).replay_body (step.toEquality sound)
        exact ⟨_, .single (.ascribeBuilt _ step), .single (.root (retains (.inr moved)))⟩

theorem ascriptionComputationRules_rootPeaks (host : Host) : RootContextPeaks (ascriptionComputationRules host) :=
  fun origin competing => ascriptionComputation_rootPeak_with (fun move => move) (ascriptionComputationRules_sound host)
    origin (fun move => move) competing

/-- Code exposure and both kinds of literal identity erasure have
one common confluent, strongly normalizing contextual subsystem. -/
theorem ascriptionComputationRules_confluent (host : Host) {source first next : CutSource scope decls}
    (left : ContextSteps (ascriptionComputationRules host) source first)
    (right : ContextSteps (ascriptionComputationRules host) source next) :
    ReductionJoin (ContextStep (ascriptionComputationRules host)) first next :=
  ContextSteps.confluent_of_rootPeaks (ascriptionComputationRules_rootPeaks host)
    (ascriptionComputationRules_terminating host) left right

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.CodeAscriptionExample

open FormationCompiler (Derivation)
open PresheafNat (terminal fibrantNat)
open PathConfluenceObstruction (eqIso registry)
open ScheduledRussellProducts (Small)

private abbrev root := Telescope.empty terminal
private abbrev decls := VariableDeclarations.default root
private def natural : Lexical.TypeReading terminal := ⟨⟨fibrantNat, .given fibrantNat⟩, none⟩
private def code : Reading terminal := .fromFormation natural
private def numeral : Section fibrantNat :=
  ⟨⟨fun site => ⟨site, (7 : Nat)⟩, fun _ _ => rfl⟩, fun _ => rfl⟩
private def decodedNumeral : Section code.asType.type :=
  cast (congrArg Section code.decodes.symm) numeral

private def decodedTerm {n : Nat} (scope : Telescope terminal n) : SurfaceAt scope code.asType.form :=
  ⟨_, .given code.asType.form decodedNumeral, rfl⟩

private def formedTerm {n : Nat} (scope : Telescope terminal n) : SurfaceAt scope natural.expected.form :=
  ⟨_, .given natural.expected.form numeral, rfl⟩

private noncomputable def fixture : Host where
  lexical := {
    conversions := registry
    typeName {c} {_} _ _ := by
      classical
      exact if same : c = terminal then some (same.symm ▸ natural.expected) else none
    termName {c} {_} scope label := by
      classical
      by_cases same : c = terminal
      · subst c
        exact some (if label = 7 then .ofDecorated (decodedTerm scope).term else .ofDecorated (formedTerm scope).term)
      · exact none
    pathHead _ := none
    pathBoundary _ := none
    glueBoundary _ := none
    kanBoundary _ _ := none
  }
  name _ _ := none
  meaning _ _ _ := none
  extension {_} {_} _ {_} {_} _ _ := none

private abbrev written : Expr .code 0 root.dimensionCount := .quote (.name 0)
private abbrev good : CutSource root decls := .name 7
private abbrev bad : CutSource root decls := .name 8

private theorem formed : Forms fixture root decls written code :=
  .quote (.typeName (by classical simp [fixture, natural]))

private theorem goodAt : Derives fixture good (.ofDecorated (decodedTerm root).term) :=
  .name (by classical simp [fixture])

private theorem badAt : Derives fixture bad (.ofDecorated (formedTerm root).term) :=
  .name (by classical simp [fixture])

private theorem equalityLookup {a b : Small terminal} (first : Derivation terminal a) (next : Derivation terminal b)
    (same : a = b) : fixture.lexical.conversions.query first next = some (eqIso same) := by
  classical
  change (if equal : a = b then some (eqIso equal) else none) = _
  exact dite_eq_left same

private theorem canonicalIso (read : Reading terminal) : decodedToFormed read = eqIso read.decodes := by
  rcases read with ⟨code, ⟨⟨carrier, form⟩, metadata⟩, equal⟩
  cases equal
  rfl

private theorem offered : fixture.lexical.conversions.query code.asType.form code.formed.expected.form =
    some (decodedToFormed code) :=
  (equalityLookup _ _ code.decodes).trans (congrArg some (canonicalIso code).symm)

private theorem exposure : CodeAscriptionExposureRoot fixture
    (.ascribeBuiltCode written good) (.ascribeBuilt (.decode written) good) := by
  have direct := (equalityLookup code.asType.form code.asType.form rfl).trans
    (congrArg some (decodedTarget_roundtrip code).symm)
  exact .expose formed goodAt offered direct

private theorem isIdentity : IdentityCodeAscriptionRoot fixture (.ascribeBuiltCode written good) good :=
  .erase formed goodAt offered

private def isDecoded {type : Small terminal} : Derivation terminal type → Bool
  | .universeTerm _ => true
  | _ => false

private theorem noErasure : ¬ IdentityCodeAscriptionRoot fixture (.ascribeBuiltCode written bad) bad := by
  intro erase
  cases erase with
  | erase formedCode atDecoded _query =>
    have same := Option.some.inj (formedCode.accepts.symm.trans formed.accepts)
    cases same
    rename_i actual
    have checks := sameReading badAt atDecoded
    have exactTag := congrArg (fun read : SurfaceReading root => isDecoded read.formation) checks
    change false = isDecoded actual.term.read.formation at exactTag
    rw [actual.formation] at exactTag
    cases exactTag

/-- Quoting a formed Nat gives a literal Russell formation. The
already decoded argument admits both directed rules. A second
argument is accepted at the same carrier but has a different
formation, so the checker cannot erase that code ascription. -/
theorem checked_russell_code_peak :
    IdentityCodeAscriptionRoot fixture (.ascribeBuiltCode written good) good ∧
      CodeAscriptionExposureRoot fixture (.ascribeBuiltCode written good) (.ascribeBuilt (.decode written) good) ∧
      IdentityAscriptionRoot fixture (.ascribeBuilt (.decode written) good) good ∧
      (∃ read, Derives fixture (.ascribeBuiltCode written bad) read) ∧
      ¬ IdentityCodeAscriptionRoot fixture (.ascribeBuiltCode written bad) bad := by
  let input := SurfaceReading.ofDecorated (formedTerm root).term
  let checked : SurfaceAt root natural.expected.form :=
    ⟨_, .convert natural.expected.form (FibrantIso.identity _) input.term, rfl⟩
  have choice : input.coerce fixture.lexical.conversions natural.expected.form = some checked :=
    (input.coerce_exact _ _ checked).mpr ⟨_, equalityLookup _ _ rfl, rfl⟩
  exact ⟨isIdentity, exposure, isIdentity.afterExposure exposure, ⟨_, .ascribeBuiltCode formed badAt choice⟩, noErasure⟩

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.CodeAscriptionExample
