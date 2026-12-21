import CubicalNativeAutomaticSigmaExposure

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.NativeCutProof.NatNormalization.DefinitiveOrdinaryHeads

open FormationCompiler (Derivation)
open GeneratedFormation (Names Resolver Certificate certify certify_complete)
open RecursiveSystemTerms (pack)
open RecursiveSystemTerms.DependentNat.Unified
open RecursiveSystemTerms.DependentNat.Unified.FormationCertificates (OrdinaryHead)
open RecursiveSystemTerms.DependentNat.Unified.AutomaticOrdinary (cutFree cutFree_replays lambdaView LambdaView)
open NativeJudgement.StepSearch (Inspection)
open PartialPrincipalSearch (Query)
open ScheduledRussellProducts (Small)

variable {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n}
  {type : Small c} {value : Section type} {names : Names}

private abbrev WithoutCuts (proof : NativeJudgement true scope value) :=
  {clean : NativeJudgement false scope value // clean.allowCuts = proof}

/-- Naming an entire chosen type is a separate test from naming the
    literal formation at which that type was selected. -/
private structure TypeMatch {old new : Presheaf.{0}} (first : Small old) (next : Small new) : Type 1 where
  exact : HEq first next

private theorem type_of_form_eq {old new : Presheaf.{0}} {first : Small old} {next : Small new}
    {source : Derivation old first} {target : Derivation new next}
    (same : GeneratedFormation.pack source = GeneratedFormation.pack target) : HEq first next := by
  have fields := Sigma.mk.inj same
  have contexts : old = new := fields.1
  cases contexts
  exact heq_of_eq (congrArg ExpectedType.type (eq_of_heq fields.2))

private def compareGiven (resolve : Resolver names) {old new : Presheaf.{0}}
    (first : Small old) (next : Small new) : Option (TypeMatch first next) := do
  let left ← certify resolve (.given first)
  let right ← certify resolve (.given next)
  if same : left.compare right = true then
    some ⟨type_of_form_eq ((left.compare_iff right).mp same)⟩
  else none

private theorem compareGiven_replays (resolve : Resolver names) (complete : resolve.Complete)
    (type : Small c) (named : Certificate names (.given type)) :
    compareGiven resolve type type = some ⟨HEq.rfl⟩ := by
  obtain ⟨actual, found⟩ := Option.isSome_iff_exists.mp (certify_complete resolve complete named)
  have same : actual.compare actual = true := (actual.compare_iff actual).mpr rfl
  simp only [compareGiven, found, Option.bind_eq_bind, Option.bind_some, dite_eq_left same]

section Lambda

variable {domain : Small c} {family : Small domain.family.total}
  {function : Section (domain.pi family)} {argument : Section domain}
  (selected : Derivation domain.family.total family)
  (fn : NativeJudgement true scope function) (arg : NativeJudgement true scope argument)

private def alignLambda (view : LambdaView fn)
    (clean : WithoutCuts view.premise) (operand : WithoutCuts arg)
    (sameDomain : view.domain = domain) (sameFamily : HEq view.family family) :
    OrdinaryHead (.apply selected fn arg) := by
  obtain ⟨D, E, head, body, premise, reads⟩ := view
  change D = domain at sameDomain
  subst D
  change HEq E family at sameFamily
  have familyExact : E = family := eq_of_heq sameFamily
  subst E
  have fields := NativeCutProof.mk.inj reads
  have valueExact : function = DependentPiSigma.lambda body := eq_of_heq fields.2.1
  subst function
  have proofExact : fn = .lambda head premise := eq_of_heq fields.2.2
  subst fn
  let typed := OrdinaryHead.lambda head selected clean.val operand.val
  let preservesBody := congrArg (fun proof => NativeJudgement.apply selected (.lambda head proof) operand.val.allowCuts) clean.property
  let preservesArg := congrArg (NativeJudgement.apply selected (.lambda head premise)) operand.property
  exact (preservesBody.trans preservesArg) ▸ typed

/-- Recover the cut-free lambda and operand, comparing the actual
    chosen types through their supplied names. The subsequent literal
    formation test may independently find or reject the redex. -/
def exposeLambdaGiven (resolve : Resolver names) : Option (OrdinaryHead (.apply selected fn arg)) := do
  let view ← lambdaView fn
  let clean ← cutFree view.premise
  let operand ← cutFree arg
  let domainMatch ← compareGiven resolve view.domain domain
  let familyMatch ← compareGiven resolve view.family family
  return alignLambda selected fn arg view clean operand (eq_of_heq domainMatch.exact) familyMatch.exact

end Lambda

/-- A second projection has two literal tails: the one selected by the
    elimination and the one actually stored by the pair. -/
private structure Tail where
  context : Presheaf.{0}
  family : Small context
  form : Derivation context family

private abbrev trail {c : Presheaf.{0}} {family : Small c} (form : Derivation c family) : Tail :=
  ⟨c, family, form⟩

private def Tail.packed (tail : Tail) : GeneratedFormation.Packed := GeneratedFormation.pack tail.form

private def pairTail : {c : Presheaf.{0}} → {n : Nat} → {scope : Telescope c n} → {type : Small c} →
    {value : Section type} → NativeJudgement true scope value → Option Tail
  | _, _, _, _, _, .pair tail _ _ => some (trail tail)
  | _, _, _, _, _, _ => none

private def pairLeftForm : {c : Presheaf.{0}} → {n : Nat} → {scope : Telescope c n} → {type : Small c} →
    {value : Section type} → NativeJudgement true scope value → Option Tail
  | _, _, _, _, _, .pair _ lhs _ => some (trail lhs.formation)
  | _, _, _, _, _, _ => none

private def projectionTags : {c : Presheaf.{0}} → {n : Nat} → {scope : Telescope c n} → {type : Small c} →
    {value : Section type} → NativeJudgement true scope value → Option (Tail × Tail)
  | _, _, _, _, _, .first head operand => (pairLeftForm operand).map fun seen => (trail head, seen)
  | _, _, _, _, _, .second tail operand => (pairTail operand).map fun seen => (trail tail, seen)
  | _, _, _, _, _, _ => none

private theorem packed_projectionTags_equal {first next : NativeCutProof scope}
    (root : (((ComputedPathBeta first next ∨ OrdinaryBeta first next) ∨ DeclaredPathRoot first next) ∨
      (GlueBeta first next ∨ KanFullBeta first next)) ∨ LeafRoot first next)
    {tails : Tail × Tail} (exposed : projectionTags first.proof = some tails) : tails.1.packed = tails.2.packed := by
  rcases root with ((((computed | ordinary) | declared) | glue | kan) | nat)
  · cases computed
    cases exposed
  · cases ordinary with
    | lambda => cases exposed
    | first tail lhs rhs =>
      have reads : lhs.allowCuts.formation = lhs.formation := by
        rw [← lhs.allowCuts.eliminate_formation, NativeJudgement.allowCuts_eliminate]
      have fields : some (trail lhs.formation, trail lhs.allowCuts.formation) = some tails := exposed
      cases Option.some.inj fields
      exact congrArg (fun form => GeneratedFormation.pack form) reads.symm
    | second => cases Option.some.inj exposed; rfl
  · cases declared <;> cases exposed
  · cases glue <;> cases exposed
  · cases kan
    cases exposed
  · cases nat <;> cases exposed

private theorem projectionTags_equal {before after : NativeJudgement true scope value}
    (root : strategyRoots.moves before after) {tails : Tail × Tail}
    (exposed : projectionTags before = some tails) : tails.1.packed = tails.2.packed :=
  packed_projectionTags_equal (first := pack before) (next := pack after) root exposed

private def rejectNamedProjection (before : NativeJudgement true scope value) (tags : Tail × Tail)
    (exposed : projectionTags before = some tags) (selected : Certificate names tags.1.form)
    (supplied : Certificate names tags.2.form) : Option (Inspection strategyRoots.moves before) :=
  if unequal : selected.compare supplied = false then
    some (.absent fun _ root => by
      have same := (selected.compare_iff supplied).mpr (projectionTags_equal root exposed)
      rw [same] at unequal
      contradiction)
  else none

/-- A mismatch of literal projection annotations refutes the native root
    even when the complete semantic families coincide. -/
def rejectProjection (resolve : Resolver names) (before : NativeJudgement true scope value) :
    Option (Inspection strategyRoots.moves before) :=
  match exposed : projectionTags before with
  | none => none
  | some tags => do
    let selected ← certify resolve tags.1.form
    let supplied ← certify resolve tags.2.form
    rejectNamedProjection before tags exposed selected supplied

/-- The typed fallback keeps the formation test independent from
    recovering the semantic domain and codomain indices. -/
def lambdaGivenQuery (resolve : Resolver names) : Query
  | _, _, _, _, _, .apply selected fn arg, _ =>
    (exposeLambdaGiven selected fn arg resolve).bind (OrdinaryHead.answer resolve)
  | _, _, _, _, _, _, _ => none

/-- Supplement literal matching ordinary decisions with independent
    typed lambda alignment and rejection of mismatched Σ tails. -/
def query (resolve : Resolver names) : Query :=
  fun before eligible =>
    (AutomaticSigma.ordinaryQuery resolve before eligible).orElse fun _ =>
      (lambdaGivenQuery resolve before eligible).orElse fun _ => rejectProjection resolve before

section LambdaCoverage

variable (resolve : Resolver names) {domain : Small c} {family : Small domain.family.total}
  (head : Derivation c domain) (selected : Derivation domain.family.total family)
  {body : Section family} {arg : Section domain}
  (premise : NativeJudgement false (.term scope domain) body) (operand : NativeJudgement false scope arg)

private theorem aligned_replays :
    alignLambda selected (.lambda head premise.allowCuts) operand.allowCuts
      ⟨domain, family, head, body, premise.allowCuts, rfl⟩ ⟨premise, rfl⟩ ⟨operand, rfl⟩ rfl HEq.rfl =
      OrdinaryHead.lambda head selected premise operand := rfl

/-- Registered chosen types recover actual ordinary exposure even
    when the literal argument or selected codomain annotations differ. -/
theorem lambda_given_exposed (complete : resolve.Complete)
    (domainNamed : Certificate names (.given domain)) (familyNamed : Certificate names (.given family)) :
    exposeLambdaGiven selected (.lambda head premise.allowCuts) operand.allowCuts resolve =
      some (OrdinaryHead.lambda head selected premise operand) := by
  simp only [exposeLambdaGiven, lambdaView, cutFree_replays, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
    compareGiven_replays resolve complete domain domainNamed, compareGiven_replays resolve complete family familyNamed]
  exact congrArg some (aligned_replays head selected premise operand)

/-- All native lambda roots of this registered class are decided,
    with the actual formation test retained in the returned inspection. -/
theorem lambda_given_query (complete : resolve.Complete)
    (domainNamed : Certificate names (.given domain)) (familyNamed : Certificate names (.given family))
    (actual : Certificate names premise.formation) (required : Certificate names selected) :
    ∃ inspected,
      lambdaGivenQuery resolve (.apply selected (.lambda head premise.allowCuts) operand.allowCuts) rfl = some inspected := by
  have exposed := lambda_given_exposed resolve head selected premise operand complete domainNamed familyNamed
  change ∃ inspected, ((exposeLambdaGiven selected (.lambda head premise.allowCuts) operand.allowCuts resolve).bind
    (OrdinaryHead.answer resolve)) = some inspected
  rw [exposed, Option.bind_some]
  exact Option.isSome_iff_exists.mp (FormationCertificates.OrdinaryHead.answer_complete resolve complete _ ⟨⟨actual⟩, ⟨required⟩⟩)

/-- A mismatch is a verified negative local decision, not a pending
    head, even when no literal formation comparison exposed the lambda. -/
theorem lambda_given_absent (complete : resolve.Complete)
    (domainNamed : Certificate names (.given domain)) (familyNamed : Certificate names (.given family))
    (actual : Certificate names premise.formation) (required : Certificate names selected)
    (different : premise.formation ≠ selected) :
    ∃ absent, lambdaGivenQuery resolve (.apply selected (.lambda head premise.allowCuts) operand.allowCuts) rfl =
      some (.absent absent) := by
  obtain ⟨left, leftAt⟩ := Option.isSome_iff_exists.mp (certify_complete resolve complete actual)
  obtain ⟨right, rightAt⟩ := Option.isSome_iff_exists.mp (certify_complete resolve complete required)
  change ∃ absent, ((exposeLambdaGiven selected (.lambda head premise.allowCuts) operand.allowCuts resolve).bind
    (OrdinaryHead.answer resolve)) = some (.absent absent)
  rw [lambda_given_exposed resolve head selected premise operand complete domainNamed familyNamed, Option.bind_some]
  simp only [OrdinaryHead.answer, leftAt, rightAt, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  unfold GeneratedFormation.lambdaByDescriptor
  cases left.decideFormation right with
  | isTrue same => exact (different same).elim
  | isFalse negative =>
    generalize inspected : PrincipalHeadDecision.lambdaQuery head selected premise operand (isFalse negative) = result
    cases result with
    | found found => cases inspected
    | absent no => exact ⟨no, rfl⟩

end LambdaCoverage
section TailCoverage

variable (resolve : Resolver names) {domain : Small c} {family : Small domain.family.total}
  (selected supplied : Derivation domain.family.total family)
  {left : Section domain} {right : Section (family.reindex left.member)}
  (lhs : NativeJudgement true scope left) (rhs : NativeJudgement true scope right)

private theorem unequal_tail (different : selected ≠ supplied) :
    ∀ after, ¬strategyRoots.moves (.second selected (.pair supplied lhs rhs)) after := by
  intro after root
  have exposed : projectionTags (.second selected (.pair supplied lhs rhs)) = some (trail selected, trail supplied) := rfl
  have exactForms := projectionTags_equal root exposed
  change GeneratedFormation.pack selected = GeneratedFormation.pack supplied at exactForms
  have exactExpected := eq_of_heq (Sigma.mk.inj exactForms).2
  exact different (eq_of_heq (ExpectedType.mk.inj exactExpected).2)

/-- If the projection names a different literal tail, generated
    descriptors provide a negative decision on the actual native head.
    The premises need not be cut-free for this rejection. -/
theorem second_tail_absent (complete : resolve.Complete)
    (selectedNamed : Certificate names selected) (suppliedNamed : Certificate names supplied)
    (different : selected ≠ supplied) :
    rejectProjection resolve (.second selected (.pair supplied lhs rhs)) =
      some (.absent (unequal_tail selected supplied lhs rhs different)) := by
  obtain ⟨first, firstAt⟩ := Option.isSome_iff_exists.mp (certify_complete resolve complete selectedNamed)
  obtain ⟨next, nextAt⟩ := Option.isSome_iff_exists.mp (certify_complete resolve complete suppliedNamed)
  have unequal : first.compare next = false := by
    cases read : first.compare next with
    | false => rfl
    | true =>
      have exactForms := (first.compare_iff next).mp read
      have exactExpected := eq_of_heq (Sigma.mk.inj exactForms).2
      exact (different (eq_of_heq (ExpectedType.mk.inj exactExpected).2)).elim
  unfold rejectProjection
  split
  · rename_i unexpected
    cases unexpected
  · rename_i tails seen
    have actual : tails = (trail selected, trail supplied) := (Option.some.inj seen).symm
    subst tails
    simp only [trail, firstAt, nextAt, Option.bind_eq_bind, Option.bind_some]
    unfold rejectNamedProjection
    rw [dite_eq_left unequal]

end TailCoverage

section FirstCoverage

variable (resolve : Resolver names) {domain : Small c} {family : Small domain.family.total}
  (requested : Derivation c domain) (tail : Derivation domain.family.total family)
  {left : Section domain} {right : Section (family.reindex left.member)}
  (lhs : NativeJudgement true scope left) (rhs : NativeJudgement true scope right)

private theorem unequal_first (different : requested ≠ lhs.formation) :
    ∀ after, ¬strategyRoots.moves (.first requested (.pair tail lhs rhs)) after := by
  intro after root
  have exposed : projectionTags (.first requested (.pair tail lhs rhs)) =
      some (trail requested, trail lhs.formation) := rfl
  have exactForms := projectionTags_equal root exposed
  change GeneratedFormation.pack requested = GeneratedFormation.pack lhs.formation at exactForms
  have exactExpected := eq_of_heq (Sigma.mk.inj exactForms).2
  exact different (eq_of_heq (ExpectedType.mk.inj exactExpected).2)

/-- Compare the two retained actual domain annotations of a first
    projection before claiming that its literal root is absent. -/
theorem first_domain_absent (complete : resolve.Complete)
    (selectedNamed : Certificate names requested) (actualNamed : Certificate names lhs.formation)
    (different : requested ≠ lhs.formation) :
    rejectProjection resolve (.first requested (.pair tail lhs rhs)) =
      some (.absent (unequal_first requested tail lhs rhs different)) := by
  obtain ⟨selected, selectedAt⟩ := Option.isSome_iff_exists.mp (certify_complete resolve complete selectedNamed)
  obtain ⟨actual, actualAt⟩ := Option.isSome_iff_exists.mp (certify_complete resolve complete actualNamed)
  have unequal : selected.compare actual = false := by
    cases read : selected.compare actual with
    | false => rfl
    | true =>
      have exactForms := (selected.compare_iff actual).mp read
      have exactExpected := eq_of_heq (Sigma.mk.inj exactForms).2
      exact (different (eq_of_heq (ExpectedType.mk.inj exactExpected).2)).elim
  unfold rejectProjection
  split
  · rename_i unexpected
    cases unexpected
  · rename_i tags seen
    have fixed : tags = (trail requested, trail lhs.formation) := (Option.some.inj seen).symm
    subst tags
    simp only [trail, selectedAt, actualAt, Option.bind_eq_bind, Option.bind_some]
    unfold rejectNamedProjection
    rw [dite_eq_left unequal]

end FirstCoverage

/-- A structural class of native proof positions with sufficient
    registrations for a definitive ordinary decision. It retains the
    actual checked premises and permits mismatched annotations. -/
inductive Covered (names : Names) : {c : Presheaf.{0}} → {n : Nat} → {s : Telescope c n} → {A : Small c} →
    {a : Section A} → NativeJudgement true s a → Prop
  | lambda {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {D : Small c} {E : Small D.family.total}
      {body : Section E} {arg : Section D} {head : Derivation c D} {selected : Derivation _ E}
      {premise : NativeJudgement false (.term s D) body} {operand : NativeJudgement false s arg}
      (domainNamed : Certificate names (.given D)) (familyNamed : Certificate names (.given E))
      (actual : Certificate names premise.formation) (required : Certificate names selected) :
      Covered names (.apply selected (.lambda head premise.allowCuts) operand.allowCuts)
  | first {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {D : Small c} {E : Small D.family.total}
      {left : Section D} {right : Section (E.reindex left.member)} {head : Derivation c D} {tail : Derivation _ E}
      {lhs : NativeJudgement false s left} {rhs : NativeJudgement false s right}
      (domainNamed : Certificate names head) (familyNamed : Certificate names (.given E))
      (exact : lhs.formation = head) : Covered names (.first head (.pair tail lhs.allowCuts rhs.allowCuts))
  | firstMismatch {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {D : Small c} {E : Small D.family.total}
      {left : Section D} {right : Section (E.reindex left.member)} {head : Derivation c D} {tail : Derivation _ E}
      {lhs : NativeJudgement true s left} {rhs : NativeJudgement true s right}
      (required : Certificate names head) (actual : Certificate names lhs.formation) (different : head ≠ lhs.formation) :
      Covered names (.first head (.pair tail lhs rhs))
  | second {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {D : Small c} {E : Small D.family.total}
      {left : Section D} {right : Section (E.reindex left.member)} {tail : Derivation _ E}
      {lhs : NativeJudgement false s left} {rhs : NativeJudgement false s right}
      (domainNamed : Certificate names (.given D)) (tailNamed : Certificate names tail)
      (actual : Certificate names rhs.formation) (required : Certificate names (.pull tail left.member)) :
      Covered names (.second tail (.pair tail lhs.allowCuts rhs.allowCuts))
  | secondMismatch {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {D : Small c} {E : Small D.family.total}
      {left : Section D} {right : Section (E.reindex left.member)} {selected supplied : Derivation _ E}
      {lhs : NativeJudgement true s left} {rhs : NativeJudgement true s right}
      (required : Certificate names selected) (actual : Certificate names supplied) (different : selected ≠ supplied) :
      Covered names (.second selected (.pair supplied lhs rhs))

private theorem hasLeft {A : Type u} (a b : Option A) (present : a.isSome = true) : (a.orElse fun _ => b).isSome = true := by
  cases a with
  | none => cases present
  | some result => rfl

private theorem hasRight {A : Type u} (a b : Option A) (present : b.isSome = true) : (a.orElse fun _ => b).isSome = true := by
  cases a with
  | none => exact present
  | some result => rfl

theorem preserves_existing (resolve : Resolver names) (before : NativeJudgement true scope value)
    (eligible : principalHead before = true) {result : Inspection strategyRoots.moves before}
    (selected : AutomaticSigma.ordinaryQuery resolve before eligible = some result) :
    query resolve before eligible = some result := by
  unfold query
  rw [selected, Option.orElse_some]

/-- Every registered native position in this structural class receives
    a genuine local inspection. This includes certified negative heads. -/
theorem covered_inspects (resolve : Resolver names) (complete : resolve.Complete)
    (before : NativeJudgement true scope value) (coverage : Covered names before)
    (eligible : principalHead before = true) :
    (query resolve before eligible).isSome = true := by
  unfold query
  cases coverage with
  | lambda domainNamed familyNamed actual required =>
    exact hasRight _ _ (hasLeft _ _ (Option.isSome_iff_exists.mpr
      (lambda_given_query resolve _ _ _ _ complete domainNamed familyNamed actual required)))
  | @first D E left right head tail lhs rhs domainNamed familyNamed exact =>
    obtain ⟨step, found⟩ := AutomaticSigma.first_contracts resolve head tail lhs rhs complete domainNamed familyNamed exact
    exact hasLeft _ _ (Option.isSome_iff_exists.mpr ⟨.found step, found⟩)
  | firstMismatch required actual different =>
    exact hasRight _ _ (hasRight _ _ (by
      rw [first_domain_absent resolve _ _ _ _ complete required actual different]
      rfl))
  | @second D E left right tail lhs rhs domainNamed tailNamed actual required =>
    apply hasLeft
    have exposed := AutomaticSigma.second_replays resolve tail lhs rhs complete domainNamed tailNamed
    change ((AutomaticSigma.expose resolve _).bind (OrdinaryHead.answer resolve)).isSome = true
    rw [exposed, Option.bind_some]
    exact FormationCertificates.OrdinaryHead.answer_complete resolve complete _ ⟨⟨actual⟩, ⟨required⟩⟩
  | secondMismatch required actual different =>
    exact hasRight _ _ (hasRight _ _ (by
      rw [second_tail_absent resolve _ _ _ _ complete required actual different]
      rfl))

/-- The partial scheduler cannot mark a covered proof position as
    pending, wherever the original compatible proof search reaches it. -/
theorem covered_not_pending (resolve : Resolver names) (complete : resolve.Complete)
    (before : NativeJudgement true scope value) (coverage : Covered names before) :
    ¬(PartialPrincipalSearch.pendingRoots (query resolve)).moves before before := by
  intro pending
  by_cases eligible : principalHead before = true
  · have available := covered_inspects resolve complete before coverage eligible
    have noneAt := pending.1
    unfold PartialPrincipalSearch.inspectHead at noneAt
    rw [dite_eq_left eligible] at noneAt
    change query resolve before eligible = none at noneAt
    rw [noneAt] at available
    cases available
  · have noneAt := pending.1
    unfold PartialPrincipalSearch.inspectHead at noneAt
    rw [dite_eq_right eligible] at noneAt
    cases noneAt

section WrittenCoverage

open RecursiveSystemTerms.DependentNat.WrittenNat (Recognizer)

variable (host : Host) (recognizer : Recognizer) {decls : VariableDeclarations scope}
  {domain : Small c} {family : Small domain.family.total}
  (head : Derivation c domain) (tail : Derivation domain.family.total family)
  (type : Source (.russell .formation) n scope.dimensionCount)

/-- Independent unified source therefore determines an actual member
    of the local coverage class, including the exact selected body
    formation. Its coverage remains usable below native contexts. -/
theorem compiled_lambda_covered (body : Source .check (n + 1) scope.dimensionCount)
    (arg : Source .check n scope.dimensionCount)
    {inside : SurfaceAt (.term scope domain) tail} {argument : SurfaceAt scope head}
    (formed : RecursiveSystemTerms.DependentNat.Unified.Derives host recognizer (_decls := decls) type (.russell .formation) ⟨⟨domain.pi family, .pi head tail⟩, none⟩)
    (bodyAt : RecursiveSystemTerms.DependentNat.Unified.Derives host recognizer (_decls := decls.termExtension head) body (.check ⟨⟨_, tail⟩, none⟩) inside)
    (argAt : RecursiveSystemTerms.DependentNat.Unified.Derives host recognizer (_decls := decls) arg (.check ⟨⟨_, head⟩, none⟩) argument)
    (domainNamed : Certificate names (.given domain)) (familyNamed : Certificate names (.given family))
    (tailNamed : Certificate names tail) :
    ∃ proof, NativeTerms.compile host recognizer (.raw (.apply (.ascribe type (.lambda body)) arg) : Written scope decls .synth) =
      some proof ∧ Covered names proof.proof :=
  ⟨pack (.apply tail (.lambda head inside.term.read.allowCuts) argument.term.read.allowCuts),
    AutomaticOrdinary.compile_lambda_application head tail inside argument host recognizer type body arg formed bodyAt argAt,
    .lambda domainNamed familyNamed (inside.formation.symm ▸ tailNamed) tailNamed⟩

variable {lhs rhs : Source .check n scope.dimensionCount}
  {left : SurfaceAt scope head} {right : SurfaceAt scope (.pull tail left.member.member)}
  (formed : RecursiveSystemTerms.DependentNat.Unified.Derives host recognizer (_decls := decls) type (.russell .formation)
    ⟨⟨domain.sigma family, .sigma head tail⟩, none⟩)
  (leftAt : RecursiveSystemTerms.DependentNat.Unified.Derives host recognizer (_decls := decls) lhs (.check ⟨⟨_, head⟩, none⟩) left)
  (rightAt : RecursiveSystemTerms.DependentNat.Unified.Derives host recognizer (_decls := decls) rhs (.check ⟨⟨_, .pull tail left.member.member⟩, none⟩) right)

include formed leftAt rightAt in
theorem compiled_first_covered (domainNamed : Certificate names head) (familyNamed : Certificate names (.given family)) :
    ∃ proof, NativeTerms.compile host recognizer (.raw (.first (.ascribe type (.pair lhs rhs))) : Written scope decls .synth) =
      some proof ∧ Covered names proof.proof :=
  ⟨pack (.first head (.pair tail left.term.read.allowCuts right.term.read.allowCuts)),
    AutomaticSigma.compile_first_projection head tail left right host recognizer type lhs rhs formed leftAt rightAt,
    .first domainNamed familyNamed left.formation⟩

include formed leftAt rightAt in
theorem compiled_second_covered (domainNamed : Certificate names (.given domain)) (tailNamed : Certificate names tail)
    (rightNamed : Certificate names (.pull tail left.member.member)) :
    ∃ proof, NativeTerms.compile host recognizer (.raw (.second (.ascribe type (.pair lhs rhs))) : Written scope decls .synth) =
      some proof ∧ Covered names proof.proof :=
  ⟨pack (.second tail (.pair tail left.term.read.allowCuts right.term.read.allowCuts)),
    AutomaticSigma.compile_second_projection head tail left right host recognizer type lhs rhs formed leftAt rightAt,
    .second domainNamed tailNamed (right.formation.symm ▸ rightNamed) rightNamed⟩

end WrittenCoverage

namespace RegisteredProjectionExample

open GeneratedFormation (Payload)
open GeneratedFormation.PullCollision (form chosen_type demoNames low high)
open RecursiveSystemTerms.DependentNat (natural zero)

private abbrev base := PresheafNat.terminal
private abbrev exampleScope := Telescope.empty base
private abbrev domain : Small base := (GeneratedFormation.pack (form false)).2.type
private abbrev family := natural domain.family.total

private theorem domainExact : (GeneratedFormation.pack (form true)).2.type = domain :=
  (chosen_type true).trans (chosen_type false).symm

private def requested : Derivation base domain :=
  cast (congrArg (Derivation base) domainExact) (form true)

private def actualLeft : Section domain :=
  cast (congrArg Section (chosen_type false).symm) (zero (c := base))

private def actualRight : Section (family.reindex actualLeft.member) :=
  (zero (c := domain.family.total)).pull actualLeft.member

private abbrev tail : Derivation domain.family.total family := .given family

private def lhs : NativeJudgement true exampleScope actualLeft := .supplied (form false) actualLeft

private def rhs : NativeJudgement true exampleScope actualRight := .supplied (.pull tail actualLeft.member) actualRight

private abbrev before := NativeJudgement.first requested (.pair tail lhs rhs)

private def moveCertificate {first next : Small base} (same : first = next)
    {source : Derivation base first} (registered : Certificate demoNames source) :
    Certificate demoNames (cast (congrArg (Derivation base) same) source) := by
  cases same
  exact registered

private theorem moveDescriptor {first next : Small base} (same : first = next)
    {source : Derivation base first} (registered : Certificate demoNames source) :
    (moveCertificate same registered).descriptor = registered.descriptor := by
  cases same
  rfl

private def requestedNamed : Certificate demoNames requested := moveCertificate domainExact high

/-- Actual typed Σ projection whose two registered domain formations
    differ only in their named pullback maps. The decision must reject
    the root even though both choose the same entire Nat family. -/
def rejectsDifferentPull : Bool :=
  match rejectNamedProjection before (trail requested, trail (form false)) rfl requestedNamed low with
  | some (.absent _) => true
  | _ => false

theorem rejectsDifferentPull_exact : rejectsDifferentPull = true := by
  have mismatch : requestedNamed.compare low = false := by
    exact (congrArg (fun key => decide (key = low.descriptor)) (moveDescriptor domainExact high)).trans rfl
  unfold rejectsDifferentPull rejectNamedProjection
  rw [dite_eq_left mismatch]

end RegisteredProjectionExample


end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.NativeCutProof.NatNormalization.DefinitiveOrdinaryHeads
