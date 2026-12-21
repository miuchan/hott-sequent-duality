import CubicalNativeAutomaticOrdinaryExposure

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.AutomaticSigma

open FormationCompiler (Derivation)
open GeneratedFormation (Names Resolver Certificate certify certify_complete)
open FormationCertificates (OrdinaryHead ExposeOrdinary)
open NativeCutProof.NatNormalization.PartialPrincipalSearch (Query)
open RecursiveSystemTerms (pack)
open ScheduledRussellProducts (Small)
open WrittenNat (Recognizer)
open AutomaticOrdinary (cutFree cutFree_replays)

variable {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {type : Small c} {value : Section type}

private abbrev WithoutCuts (proof : NativeJudgement true scope value) :=
  {clean : NativeJudgement false scope value // clean.allowCuts = proof}

/-- Read the native pair at its own domain and dependent codomain.
    Its packed equation retains both exact premise proofs. -/
structure PairView (proof : NativeJudgement true scope value) where
  domain : Small c
  family : Small domain.family.total
  tail : Derivation domain.family.total family
  left : Section domain
  right : Section (family.reindex left.member)
  lhs : NativeJudgement true scope left
  rhs : NativeJudgement true scope right
  reads : pack proof = pack (.pair tail lhs rhs)

def pairView : {c : Presheaf.{0}} → {n : Nat} → {scope : Telescope c n} → {type : Small c} → {value : Section type} →
    (proof : NativeJudgement true scope value) → Option (PairView proof)
  | _, _, _, _, _, .pair tail lhs rhs => some ⟨_, _, tail, _, _, lhs, rhs, rfl⟩
  | _, _, _, _, _, _ => none

private theorem alignedForms {old new : Presheaf.{0}} {first : Small old} {next : Small new}
    {source : Derivation old first} {target : Derivation new next}
    (same : GeneratedFormation.pack source = GeneratedFormation.pack target) : HEq first next ∧ HEq source target := by
  have sites := Sigma.mk.inj same
  have contexts : old = new := sites.1
  cases contexts
  have types := ExpectedType.mk.inj (eq_of_heq sites.2)
  exact ⟨heq_of_eq types.1, types.2⟩

private structure FormationAlignment {old new : Presheaf.{0}} {first : Small old} {next : Small new}
    (source : Derivation old first) (target : Derivation new next) : Type 1 where
  types : HEq first next
  forms : HEq source target

private structure TypeAlignment {old new : Presheaf.{0}} (first : Small old) (next : Small new) : Type 1 where
  types : HEq first next

/-- Compare actual registered descriptors, including their complete
    native types and their literal formation derivations. -/
private def compareForms {names : Names} (resolve : Resolver names)
    {old new : Presheaf.{0}} {first : Small old} {next : Small new}
    (source : Derivation old first) (target : Derivation new next) :
    Option (FormationAlignment source target) := do
  let left ← certify resolve source
  let right ← certify resolve target
  if agrees : left.compare right = true then
    let aligned := alignedForms ((left.compare_iff right).mp agrees)
    some ⟨aligned.1, aligned.2⟩
  else none

private theorem compareForms_replays {names : Names} (resolve : Resolver names) (complete : resolve.Complete)
    {form : Derivation c type} (named : Certificate names form) :
    compareForms resolve form form = some ⟨HEq.rfl, HEq.rfl⟩ := by
  obtain ⟨found, chosen⟩ := Option.isSome_iff_exists.mp (certify_complete resolve complete named)
  have same : found.compare found = true := (found.compare_iff found).mpr rfl
  simp only [compareForms, chosen, Option.bind_eq_bind, Option.bind_some, dite_eq_left same]

private def compareTypes {names : Names} (resolve : Resolver names)
    {old new : Presheaf.{0}} {first : Small old} {next : Small new}
    (source : Derivation old first) (target : Derivation new next) :
    Option (TypeAlignment first next) :=
  (compareForms resolve source target).map fun aligned => ⟨aligned.types⟩

private theorem certify_transport {names : Names} (resolve : Resolver names)
    {first next : Derivation c type} (same : first = next) {found : Certificate names next}
    (accepted : certify resolve next = some found) :
    certify resolve first = some (same.symm ▸ found) := by
  cases same
  exact accepted

private theorem compareTypes_replays {names : Names} (resolve : Resolver names) (complete : resolve.Complete)
    {form : Derivation c type} (named : Certificate names form) :
    compareTypes resolve form form = some ⟨HEq.rfl⟩ :=
  congrArg (Option.map fun (aligned : FormationAlignment form form) => (⟨aligned.types⟩ : TypeAlignment type type)) (compareForms_replays resolve complete named)

section Projections

variable {domain : Small c} {family : Small domain.family.total}
  {pair : Section (domain.sigma family)} (proof : NativeJudgement true scope pair)

private def directFirst (head : Derivation c domain) (tail : Derivation domain.family.total family)
    {left : Section domain} {right : Section (family.reindex left.member)}
    {lhs : NativeJudgement true scope left} {rhs : NativeJudgement true scope right}
    (first : WithoutCuts lhs) (next : WithoutCuts rhs) :
    OrdinaryHead (.first head (.pair tail lhs rhs)) :=
  let typed := OrdinaryHead.first head tail first.val next.val
  let preserveLeft := congrArg (fun arg => NativeJudgement.first head (.pair tail arg next.val.allowCuts)) first.property
  let preserveRight := congrArg (fun arg => NativeJudgement.first head (.pair tail lhs arg)) next.property
  (preserveLeft.trans preserveRight) ▸ typed

private def directSecond (tail : Derivation domain.family.total family)
    {left : Section domain} {right : Section (family.reindex left.member)}
    {lhs : NativeJudgement true scope left} {rhs : NativeJudgement true scope right}
    (first : WithoutCuts lhs) (next : WithoutCuts rhs) :
    OrdinaryHead (.second tail (.pair tail lhs rhs)) :=
  let typed := OrdinaryHead.second tail first.val next.val
  let preserveLeft := congrArg (fun arg => NativeJudgement.second tail (.pair tail arg next.val.allowCuts)) first.property
  let preserveRight := congrArg (fun arg => NativeJudgement.second tail (.pair tail lhs arg)) next.property
  (preserveLeft.trans preserveRight) ▸ typed

private def alignedFirst (head : Derivation c domain) (view : PairView proof)
    (lhsClean : WithoutCuts view.lhs) (rhsClean : WithoutCuts view.rhs)
    (sameDomain : view.domain = domain) (sameFamily : HEq view.family family) :
    OrdinaryHead (.first head proof) := by
  obtain ⟨D, E, tail, left, right, lhs, rhs, reads⟩ := view
  change D = domain at sameDomain
  subst D
  change HEq E family at sameFamily
  have aligns : E = family := eq_of_heq sameFamily
  subst E
  have fields := NativeCutProof.mk.inj reads
  have samePair : pair = pairTerm left right := eq_of_heq fields.2.1
  subst pair
  have sameProof : proof = .pair tail lhs rhs := eq_of_heq fields.2.2
  subst proof
  exact directFirst head tail lhsClean rhsClean

private def alignedSecond (selected : Derivation domain.family.total family) (view : PairView proof)
    (lhsClean : WithoutCuts view.lhs) (rhsClean : WithoutCuts view.rhs)
    (sameDomain : view.domain = domain) (sameFamily : HEq view.family family) (sameTail : HEq view.tail selected) :
    OrdinaryHead (.second selected proof) := by
  obtain ⟨D, E, tail, left, right, lhs, rhs, reads⟩ := view
  change D = domain at sameDomain
  subst D
  change HEq E family at sameFamily
  have aligns : E = family := eq_of_heq sameFamily
  subst E
  have exactTail : tail = selected := eq_of_heq sameTail
  subst tail
  have fields := NativeCutProof.mk.inj reads
  have samePair : pair = pairTerm left right := eq_of_heq fields.2.1
  subst pair
  have sameProof : proof = .pair selected lhs rhs := eq_of_heq fields.2.2
  subst proof
  exact directSecond selected lhsClean rhsClean

/-- The selected first projection supplies a formation for the domain.
    Its other family is compared through the registered supplied types. -/
def exposeFirst {names : Names} (resolve : Resolver names) (head : Derivation c domain) :
    Option (OrdinaryHead (.first head proof)) := do
  let view ← pairView proof
  let lhs ← cutFree view.lhs
  let rhs ← cutFree view.rhs
  let domainComparison ← (compareTypes resolve lhs.val.formation head).orElse fun _ =>
    compareTypes resolve (.given view.domain) (.given domain)
  let familyComparison ← compareTypes resolve (.given view.family) (.given family)
  return alignedFirst proof head view lhs rhs (eq_of_heq domainComparison.types) familyComparison.types

/-- The tail selected by the second projection must be the same
    dependent formation as the pair's tail, not merely the same family. -/
def exposeSecond {names : Names} (resolve : Resolver names) (tail : Derivation domain.family.total family) :
    Option (OrdinaryHead (.second tail proof)) := do
  let view ← pairView proof
  let lhs ← cutFree view.lhs
  let rhs ← cutFree view.rhs
  let domainComparison ← compareTypes resolve (.given view.domain) (.given domain)
  let tailComparison ← compareForms resolve view.tail tail
  return alignedSecond proof tail view lhs rhs (eq_of_heq domainComparison.types)
    tailComparison.types tailComparison.forms

end Projections

/-- Compute the typed projection exposure from the original native
    proof, using only the registered primitive formation fields. -/
def expose {names : Names} (resolve : Resolver names) : ExposeOrdinary
  | _, _, _, _, _, .first head projected => exposeFirst projected resolve head
  | _, _, _, _, _, .second tail projected => exposeSecond projected resolve tail
  | _, _, _, _, _, _ => none

def query {names : Names} (resolve : Resolver names) : Query :=
  FormationCertificates.query resolve (expose resolve)

/-- Schedule the automatically exposed lambda and Σ rules together. -/
def ordinaryQuery {names : Names} (resolve : Resolver names) : Query :=
  fun before eligible => (AutomaticOrdinary.query resolve before eligible).orElse fun _ => query resolve before eligible

section Replay

variable {names : Names} {domain : Small c} {family : Small domain.family.total}
  (resolve : Resolver names) (head : Derivation c domain) (tail : Derivation domain.family.total family)
  {left : Section domain} {right : Section (family.reindex left.member)}
  (lhs : NativeJudgement false scope left) (rhs : NativeJudgement false scope right)

private theorem alignedFirst_replays :
    alignedFirst (.pair tail lhs.allowCuts rhs.allowCuts) head ⟨domain, family, tail, left, right, lhs.allowCuts, rhs.allowCuts, rfl⟩
      ⟨lhs, rfl⟩ ⟨rhs, rfl⟩ rfl HEq.rfl = OrdinaryHead.first head tail lhs rhs := rfl

private theorem alignedSecond_replays :
    alignedSecond (.pair tail lhs.allowCuts rhs.allowCuts) tail ⟨domain, family, tail, left, right, lhs.allowCuts, rhs.allowCuts, rfl⟩
      ⟨lhs, rfl⟩ ⟨rhs, rfl⟩ rfl HEq.rfl HEq.rfl = OrdinaryHead.second tail lhs rhs := rfl

/-- A literal first projection is exposed without comparing semantic
    Σ families for injectivity or supplying the original proof view. -/
theorem first_replays (complete : resolve.Complete)
    (domainNamed : Certificate names head) (familyNamed : Certificate names (.given family))
    (domainExact : lhs.formation = head) :
    expose resolve (.first head (.pair tail lhs.allowCuts rhs.allowCuts)) =
      some (OrdinaryHead.first head tail lhs rhs) := by
  subst head
  simp only [expose, exposeFirst, pairView, cutFree_replays, Option.bind_eq_bind, Option.bind_some,
    compareTypes_replays resolve complete domainNamed, compareTypes_replays resolve complete familyNamed, Option.orElse_some]
  exact congrArg some (alignedFirst_replays lhs.formation tail lhs rhs)

/-- The actual pair tail is kept when exposing the second projection. -/
theorem second_replays (complete : resolve.Complete)
    (domainNamed : Certificate names (.given domain)) (tailNamed : Certificate names tail) :
    expose resolve (.second tail (.pair tail lhs.allowCuts rhs.allowCuts)) =
      some (OrdinaryHead.second tail lhs rhs) := by
  simp only [expose, exposeSecond, pairView, cutFree_replays, Option.bind_eq_bind, Option.bind_some,
    compareTypes_replays resolve complete domainNamed, compareForms_replays resolve complete tailNamed]
  exact congrArg some (alignedSecond_replays tail lhs rhs)

/-- Registered literally typed first projections produce a genuine
    principal reduction with the independently checked left field. -/
theorem first_contracts (complete : resolve.Complete)
    (domainNamed : Certificate names head) (familyNamed : Certificate names (.given family))
    (domainExact : lhs.formation = head) :
    ∃ step, ordinaryQuery resolve (.first head (.pair tail lhs.allowCuts rhs.allowCuts)) rfl = some (.found step) := by
  change ∃ step, ((expose resolve (.first head (.pair tail lhs.allowCuts rhs.allowCuts))).bind
    (OrdinaryHead.answer resolve)) = some (.found step)
  rw [first_replays resolve head tail lhs rhs complete domainNamed familyNamed domainExact, Option.bind_some]
  obtain ⟨actual, actualAt⟩ := Option.isSome_iff_exists.mp (certify_complete resolve complete domainNamed)
  subst head
  simp only [OrdinaryHead.answer, actualAt, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  unfold GeneratedFormation.firstByDescriptor
  cases Certificate.decideFormation actual actual with
  | isTrue same =>
    cases same
    exact ⟨_, rfl⟩
  | isFalse invalid => exact (invalid rfl).elim

/-- The second projection contracts only at the formation selected by
    the independently checked first field of the actual pair. -/
theorem second_contracts (complete : resolve.Complete)
    (domainNamed : Certificate names (.given domain)) (tailNamed : Certificate names tail)
    (fibreNamed : Certificate names (.pull tail left.member))
    (fibreExact : rhs.formation = .pull tail left.member) :
    ∃ step, ordinaryQuery resolve (.second tail (.pair tail lhs.allowCuts rhs.allowCuts)) rfl = some (.found step) := by
  change ∃ step, ((expose resolve (.second tail (.pair tail lhs.allowCuts rhs.allowCuts))).bind
    (OrdinaryHead.answer resolve)) = some (.found step)
  rw [second_replays resolve tail lhs rhs complete domainNamed tailNamed, Option.bind_some]
  obtain ⟨actual, actualAt⟩ := Option.isSome_iff_exists.mp (certify_complete resolve complete fibreNamed)
  have rhsAt := certify_transport resolve fibreExact actualAt
  simp only [OrdinaryHead.answer, actualAt, rhsAt, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  unfold GeneratedFormation.secondByDescriptor
  cases Certificate.decideFormation (fibreExact.symm ▸ actual) actual with
  | isTrue same => exact ⟨_, rfl⟩
  | isFalse invalid => exact (invalid fibreExact).elim

end Replay

section Written

variable {domain : Small c} {family : Small domain.family.total}
  (head : Derivation c domain) (tail : Derivation domain.family.total family)
  (first : SurfaceAt scope head) (next : SurfaceAt scope (.pull tail first.member.member))

private def directSum : SurfaceReading.SumHead scope :=
  ⟨domain, family, head, tail, pairTerm first.member next.member, .pair tail first.term next.term,
    congrArg (fun form => Derivation.sigma form tail) first.formation⟩

private theorem selectsSum :
    (SurfaceReading.ofDecorated (.pair tail first.term next.term)).sumHead = some (directSum head tail first next) := by
  cases first with
  | mk member term formed =>
    cases formed
    rfl

variable (host : Host) (recognizer : Recognizer) {decls : VariableDeclarations scope}
  (type : Source (.russell .formation) n scope.dimensionCount) (lhs rhs : Source .check n scope.dimensionCount)

private abbrev writtenFirst : Written scope decls .synth := .raw (.first (.ascribe type (.pair lhs rhs)))
private abbrev writtenSecond : Written scope decls .synth := .raw (.second (.ascribe type (.pair lhs rhs)))

private theorem checked_pair
    (formed : Derives host recognizer (_decls := decls) type (.russell .formation) ⟨⟨domain.sigma family, .sigma head tail⟩, none⟩)
    (leftAt : Derives host recognizer (_decls := decls) lhs (.check ⟨⟨_, head⟩, none⟩) first)
    (rightAt : Derives host recognizer (_decls := decls) rhs (.check ⟨⟨_, .pull tail first.member.member⟩, none⟩) next) :
    Derives host recognizer (_decls := decls) (.ascribe type (.pair lhs rhs)) .synth
      (.ofDecorated (.pair tail first.term next.term)) := by
  let expected : Lexical.TypeReading c := ⟨⟨domain.sigma family, .sigma head tail⟩, none⟩
  have pairAt : Derives host recognizer (_decls := decls) (.pair lhs rhs) (.check expected)
      (ExpectedType.pairResult tail first next) :=
    Derives.pair (goal := expected) (site := Lexical.IntroductionSite.direct) rfl leftAt rightAt
  exact Derives.ascribe formed pairAt

/-- The first projection emits the actual pair proof and selects its
    declared domain, including the original left and right proof trees. -/
theorem compile_first_projection
    (formed : Derives host recognizer (_decls := decls) type (.russell .formation) ⟨⟨domain.sigma family, .sigma head tail⟩, none⟩)
    (leftAt : Derives host recognizer (_decls := decls) lhs (.check ⟨⟨_, head⟩, none⟩) first)
    (rightAt : Derives host recognizer (_decls := decls) rhs (.check ⟨⟨_, .pull tail first.member.member⟩, none⟩) next) :
    NativeTerms.compile host recognizer (writtenFirst (decls := decls) type lhs rhs) =
      some (pack (.first head (.pair tail first.term.read.allowCuts next.term.read.allowCuts))) := by
  have reading := Derives.first (checked_pair head tail first next host recognizer type lhs rhs formed leftAt rightAt)
    (congrArg (Option.map SurfaceReading.SumHead.firstExact) (selectsSum head tail first next))
  rw [NativeTerms.compile, (run_iff host recognizer _ _ _).mpr reading]
  rfl

/-- The second projection keeps the tail and the first field that
    determines its dependent target. -/
theorem compile_second_projection
    (formed : Derives host recognizer (_decls := decls) type (.russell .formation) ⟨⟨domain.sigma family, .sigma head tail⟩, none⟩)
    (leftAt : Derives host recognizer (_decls := decls) lhs (.check ⟨⟨_, head⟩, none⟩) first)
    (rightAt : Derives host recognizer (_decls := decls) rhs (.check ⟨⟨_, .pull tail first.member.member⟩, none⟩) next) :
    NativeTerms.compile host recognizer (writtenSecond (decls := decls) type lhs rhs) =
      some (pack (.second tail (.pair tail first.term.read.allowCuts next.term.read.allowCuts))) := by
  have reading := Derives.second (checked_pair head tail first next host recognizer type lhs rhs formed leftAt rightAt)
    (congrArg (Option.map SurfaceReading.SumHead.secondExact) (selectsSum head tail first next))
  rw [NativeTerms.compile, (run_iff host recognizer _ _ _).mpr reading]
  rfl

variable {names : Names} (resolve : Resolver names)

theorem written_first_contracts
    (formed : Derives host recognizer (_decls := decls) type (.russell .formation) ⟨⟨domain.sigma family, .sigma head tail⟩, none⟩)
    (leftAt : Derives host recognizer (_decls := decls) lhs (.check ⟨⟨_, head⟩, none⟩) first)
    (rightAt : Derives host recognizer (_decls := decls) rhs (.check ⟨⟨_, .pull tail first.member.member⟩, none⟩) next)
    (complete : resolve.Complete) (domainNamed : Certificate names head) (familyNamed : Certificate names (.given family)) :
    ∃ proof, NativeTerms.compile host recognizer (writtenFirst (decls := decls) type lhs rhs) = some proof ∧
      ∃ step, NativeCutProof.NatNormalization.PartialPrincipalSearch.inspectHead (ordinaryQuery resolve) proof.proof =
        some (.found step) := by
  refine ⟨pack (.first head (.pair tail first.term.read.allowCuts next.term.read.allowCuts)),
    compile_first_projection head tail first next host recognizer type lhs rhs formed leftAt rightAt, ?_⟩
  change ∃ step, ordinaryQuery resolve (.first head (.pair tail first.term.read.allowCuts next.term.read.allowCuts))
    rfl = some (.found step)
  exact first_contracts resolve head tail first.term.read next.term.read complete domainNamed familyNamed first.formation

/-- Actual unified written inference supplies the entire dependent
    second projection and a verified automatic principal step. -/
theorem written_second_contracts
    (formed : Derives host recognizer (_decls := decls) type (.russell .formation) ⟨⟨domain.sigma family, .sigma head tail⟩, none⟩)
    (leftAt : Derives host recognizer (_decls := decls) lhs (.check ⟨⟨_, head⟩, none⟩) first)
    (rightAt : Derives host recognizer (_decls := decls) rhs (.check ⟨⟨_, .pull tail first.member.member⟩, none⟩) next)
    (complete : resolve.Complete) (domainNamed : Certificate names (.given domain)) (tailNamed : Certificate names tail)
    (fibreNamed : Certificate names (.pull tail first.member.member)) :
    ∃ proof, NativeTerms.compile host recognizer (writtenSecond (decls := decls) type lhs rhs) = some proof ∧
      proof.inferredMember =
        ⟨_, sigmaSecond (pairTerm first.member next.member), .pull tail (sigmaFirst (pairTerm first.member next.member)).member⟩ ∧
      ∃ step, NativeCutProof.NatNormalization.PartialPrincipalSearch.inspectHead (ordinaryQuery resolve) proof.proof =
        some (.found step) := by
  refine ⟨pack (.second tail (.pair tail first.term.read.allowCuts next.term.read.allowCuts)),
    compile_second_projection head tail first next host recognizer type lhs rhs formed leftAt rightAt, rfl, ?_⟩
  change ∃ step, ordinaryQuery resolve (.second tail (.pair tail first.term.read.allowCuts next.term.read.allowCuts))
    rfl = some (.found step)
  exact second_contracts resolve tail first.term.read next.term.read complete domainNamed tailNamed fibreNamed next.formation

end Written


end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.AutomaticSigma
