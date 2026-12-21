import CubicalSignatureKaposiKovacsDisplayedMemberCompatibility
import CubicalSignatureKaposiKovacsDisplayedScopedEvaluation
import CubicalSignatureKaposiKovacsDisplayedMemberWeakening

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedScopedEvaluation

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsDisplayedLocalCodes (CheckedCode ScopeWeakening)
open SignatureKaposiKovacsDisplayedCodeWeakening (recheck recheck_name)
open SignatureKaposiKovacsDisplayedOlderPositive (PredicateAt)
open SignatureLexicalTypeClosure (Value)
open SignatureKaposiKovacsDisplayedDecodedSpine (Reading)
open SignatureKaposiKovacsDisplayedRecursiveArgument
  (Roots Members Source tryLiftAt tryLiftAtCompatible tryLiftAt_eq_byCode tryLiftAtCompatible_eq_byCode
    tryLiftAtCompatible_exact tryLiftAtCompatible_iff expectedDisplayedCode liftAtByCode
    identityDomain identity_site_reads predicate_agreement)
open SignatureKaposiKovacsDisplayedRecursiveAtoms
  (Codes MemberBetas MemberJs CodeRules Readback evaluateWith reflexive)
open SignatureKaposiKovacsDisplayedSmallIdentity
  (LiftedMember memberIdentityChecked memberInPrefix memberInPrefix_parameter)

universe u

noncomputable section

variable {host : Host.{u}} {scope : Scope.{u}} {P : Context.{u}} {over : Map P scope.total}

/-- The two independently checkable conditions for interpreting a
previously read member at an actual written annotation. -/
structure CompatibleMember {type source : RawTerm} (domain : CheckedCode host over type)
    (member : Reading host over source) where
  converted : Source member domain.code (Map.identityMap scope.total)
  display : member.displayedCode = expectedDisplayedCode converted

namespace CompatibleMember

variable {type source : RawTerm} {domain : CheckedCode host over type}
  {member : Reading host over source} (accepted : CompatibleMember domain member)

def lifted : LiftedMember over domain.code domain.witness host source :=
  liftAtByCode accepted.converted accepted.display

theorem lift_reads : tryLiftAt domain member = some accepted.lifted :=
  ((tryLiftAt_eq_byCode domain member).trans (tryLiftAtCompatible_eq_byCode domain member).symm).trans
    (tryLiftAtCompatible_exact domain member accepted.converted accepted.display)

theorem of_read {lifted : LiftedMember over domain.code domain.witness host source}
    (found : tryLiftAt domain member = some lifted) :
    ∃ accepted : CompatibleMember domain member, lifted = accepted.lifted := by
  have compatible : (tryLiftAtCompatible domain member).isSome := by
    rw [tryLiftAtCompatible_eq_byCode, ← tryLiftAt_eq_byCode, found]
    rfl
  obtain ⟨converted, display⟩ := (tryLiftAtCompatible_iff domain member).mp compatible
  let accepted : CompatibleMember domain member := ⟨converted, display⟩
  exact ⟨accepted, Option.some.inj (found.symm.trans accepted.lift_reads)⟩

end CompatibleMember

private def identityRule {type left right : RawTerm}
    (annotation : Option (CheckedCode host over type))
    (first : Option (Reading host over left)) (last : Option (Reading host over right)) :
    Option (Readback host over (.memberIdentity type left right)) := do
  let domain ← annotation
  let first ← first
  let last ← last
  let lower ← tryLiftAt domain first
  let upper ← tryLiftAt domain last
  return .code (memberIdentityChecked domain lower upper)

private def reflexivityRule {type source : RawTerm}
    (annotation : Option (CheckedCode host over type)) (point : Option (Reading host over source)) :
    Option (Readback host over (.memberRefl type source)) := do
  let domain ← annotation
  let point ← point
  let selected ← tryLiftAt domain point
  return .member (reflexive domain selected)

section Runtime

variable (roots : Roots host over) (codes : Codes host over) (members : Members host over)
  (betas : MemberBetas host over) (calls : MemberJs host over) (rules : CodeRules host over)

private abbrev scopedRead (source : RawTerm) := evaluateWith roots codes members betas source calls rules

private abbrev stored (source : RawTerm) : Option (Readback host over source) :=
  (codes source).map Readback.code |>.orElse (fun _ => (members source).map Readback.member)

private theorem evaluateWith_identity_eq (type left right : RawTerm) :
    scopedRead roots codes members betas calls rules (.memberIdentity type left right) =
      (identityRule ((scopedRead roots codes members betas calls rules type).bind Readback.asCode)
        ((scopedRead roots codes members betas calls rules left).bind Readback.asMember)
        ((scopedRead roots codes members betas calls rules right).bind Readback.asMember)).orElse
        (fun _ => stored codes members (.memberIdentity type left right)) :=
  rfl

private theorem evaluateWith_reflexivity_eq (type source : RawTerm) :
    scopedRead roots codes members betas calls rules (.memberRefl type source) =
      (reflexivityRule ((scopedRead roots codes members betas calls rules type).bind Readback.asCode)
        ((scopedRead roots codes members betas calls rules source).bind Readback.asMember)).orElse
        (fun _ => stored codes members (.memberRefl type source)) :=
  rfl

end Runtime

variable (reader : Reader host over)

private abbrev saved (source : RawTerm) : Option (Readback host over source) :=
  stored reader.codes reader.members source

private theorem evaluate_identity_eq (depth : Nat) (type left right : RawTerm) :
    evaluate depth reader (.memberIdentity type left right) =
      (identityRule (readCode depth reader type) (readMember depth reader left) (readMember depth reader right)).orElse
        (fun _ => saved reader (.memberIdentity type left right)) := by
  cases depth <;> exact evaluateWith_identity_eq reader.roots reader.codes reader.members _ _ _ type left right

private theorem evaluate_reflexivity_eq (depth : Nat) (type source : RawTerm) :
    evaluate depth reader (.memberRefl type source) =
      (reflexivityRule (readCode depth reader type) (readMember depth reader source)).orElse
        (fun _ => saved reader (.memberRefl type source)) := by
  cases depth <;> exact evaluateWith_reflexivity_eq reader.roots reader.codes reader.members _ _ _ type source

private abbrev recoveredCode (depth : Nat) (source : RawTerm) :=
  (evaluateRecovered depth reader source).bind Readback.asCode

private abbrev recoveredMember (depth : Nat) (source : RawTerm) :=
  (evaluateRecovered depth reader source).bind Readback.asMember

private theorem evaluateRecovered_identity_eq (depth : Nat) (type left right : RawTerm) :
    evaluateRecovered depth reader (.memberIdentity type left right) =
      (identityRule (recoveredCode reader depth type) (recoveredMember reader depth left) (recoveredMember reader depth right)).orElse
        (fun _ => saved reader (.memberIdentity type left right)) := by
  cases depth <;> exact evaluateWith_identity_eq reader.roots reader.codes reader.members _ _ _ type left right

private theorem evaluateRecovered_reflexivity_eq (depth : Nat) (type source : RawTerm) :
    evaluateRecovered depth reader (.memberRefl type source) =
      (reflexivityRule (recoveredCode reader depth type) (recoveredMember reader depth source)).orElse
        (fun _ => saved reader (.memberRefl type source)) := by
  cases depth <;> exact evaluateWith_reflexivity_eq reader.roots reader.codes reader.members _ _ _ type source

private theorem identityRule_exact {type left right : RawTerm} {domain : CheckedCode host over type}
    {first : Reading host over left} {last : Reading host over right}
    (lower : CompatibleMember domain first) (upper : CompatibleMember domain last) :
    identityRule (some domain) (some first) (some last) = some (.code (memberIdentityChecked domain lower.lifted upper.lifted)) := by
  simp only [identityRule, Option.bind_eq_bind, Option.bind_some, lower.lift_reads, upper.lift_reads, Option.pure_def]

private theorem reflexivityRule_exact {type source : RawTerm} {domain : CheckedCode host over type}
    {point : Reading host over source} (accepted : CompatibleMember domain point) :
    reflexivityRule (some domain) (some point) = some (.member (reflexive domain accepted.lifted)) := by
  simp only [reflexivityRule, Option.bind_eq_bind, Option.bind_some, accepted.lift_reads, Option.pure_def]

/-- Actual antecedent readings and compatible endpoints determine the
    displayed identity code through the primary scoped rule. -/
theorem readCode_memberIdentity_exact (depth : Nat) {type left right : RawTerm}
    {domain : CheckedCode host over type} {first : Reading host over left} {last : Reading host over right}
    (annotation : readCode depth reader type = some domain)
    (firstRead : readMember depth reader left = some first) (lastRead : readMember depth reader right = some last)
    (lower : CompatibleMember domain first) (upper : CompatibleMember domain last) :
    readCode depth reader (.memberIdentity type left right) = some (memberIdentityChecked domain lower.lifted upper.lifted) := by
  unfold readCode
  rw [evaluate_identity_eq, annotation, firstRead, lastRead, identityRule_exact lower upper]
  rfl

/-- Actual antecedent readings and the converted point determine the
    whole displayed reflexivity reading. -/
theorem readMember_memberRefl_exact (depth : Nat) {type source : RawTerm}
    {domain : CheckedCode host over type} {point : Reading host over source}
    (annotation : readCode depth reader type = some domain) (pointRead : readMember depth reader source = some point)
    (accepted : CompatibleMember domain point) :
    readMember depth reader (.memberRefl type source) = some (reflexive domain accepted.lifted) := by
  unfold readMember
  rw [evaluate_reflexivity_eq, annotation, pointRead, reflexivityRule_exact accepted]
  rfl

theorem evaluateRecovered_memberIdentity_exact (depth : Nat) {type left right : RawTerm}
    {domain : CheckedCode host over type} {first : Reading host over left} {last : Reading host over right}
    (annotation : (evaluateRecovered depth reader type).bind Readback.asCode = some domain)
    (firstRead : (evaluateRecovered depth reader left).bind Readback.asMember = some first)
    (lastRead : (evaluateRecovered depth reader right).bind Readback.asMember = some last)
    (lower : CompatibleMember domain first) (upper : CompatibleMember domain last) :
    evaluateRecovered depth reader (.memberIdentity type left right) = some (.code (memberIdentityChecked domain lower.lifted upper.lifted)) := by
  change recoveredCode reader depth type = some domain at annotation
  change recoveredMember reader depth left = some first at firstRead
  change recoveredMember reader depth right = some last at lastRead
  rw [evaluateRecovered_identity_eq, annotation, firstRead, lastRead, identityRule_exact lower upper]
  rfl

theorem evaluateRecovered_memberRefl_exact (depth : Nat) {type source : RawTerm}
    {domain : CheckedCode host over type} {point : Reading host over source}
    (annotation : (evaluateRecovered depth reader type).bind Readback.asCode = some domain)
    (pointRead : (evaluateRecovered depth reader source).bind Readback.asMember = some point)
    (accepted : CompatibleMember domain point) :
    evaluateRecovered depth reader (.memberRefl type source) = some (.member (reflexive domain accepted.lifted)) := by
  change recoveredCode reader depth type = some domain at annotation
  change recoveredMember reader depth source = some point at pointRead
  rw [evaluateRecovered_reflexivity_eq, annotation, pointRead, reflexivityRule_exact accepted]
  rfl

private theorem identityRule_iff {type left right : RawTerm}
    (annotation : Option (CheckedCode host over type))
    (first : Option (Reading host over left)) (last : Option (Reading host over right))
    (output : CheckedCode host over (.memberIdentity type left right)) :
    (identityRule annotation first last).bind Readback.asCode = some output ↔
      ∃ domain, annotation = some domain ∧
        ∃ firstValue, first = some firstValue ∧
          ∃ lastValue, last = some lastValue ∧
            ∃ (lower : CompatibleMember domain firstValue) (upper : CompatibleMember domain lastValue),
              output = memberIdentityChecked domain lower.lifted upper.lifted := by
  constructor
  · intro found
    simp only [identityRule, Option.bind_eq_bind, Option.bind_assoc, Option.bind_eq_some_iff] at found
    obtain ⟨domain, typed, firstValue, firstRead, lastValue, lastRead, lower, lowerRead, upper, upperRead, result⟩ := found
    obtain ⟨low, rfl⟩ := CompatibleMember.of_read lowerRead
    obtain ⟨high, rfl⟩ := CompatibleMember.of_read upperRead
    obtain ⟨observed, produced, outputRead⟩ := result
    have chosen : Readback.code (memberIdentityChecked domain low.lifted high.lifted) = observed :=
      Option.some.inj produced
    subst observed
    exact ⟨domain, typed, firstValue, firstRead, lastValue, lastRead, low, high, (Option.some.inj outputRead).symm⟩
  · rintro ⟨domain, typed, firstValue, firstRead, lastValue, lastRead, low, high, rfl⟩
    rw [typed, firstRead, lastRead, identityRule_exact low high]
    rfl

private theorem reflexivityRule_iff {type source : RawTerm}
    (annotation : Option (CheckedCode host over type)) (point : Option (Reading host over source))
    (output : Reading host over (.memberRefl type source)) :
    (reflexivityRule annotation point).bind Readback.asMember = some output ↔
      ∃ domain, annotation = some domain ∧
        ∃ pointValue, point = some pointValue ∧
          ∃ accepted : CompatibleMember domain pointValue, output = reflexive domain accepted.lifted := by
  constructor
  · intro found
    simp only [reflexivityRule, Option.bind_eq_bind, Option.bind_assoc, Option.bind_eq_some_iff] at found
    obtain ⟨domain, typed, pointValue, pointRead, lifted, liftRead, result⟩ := found
    obtain ⟨accepted, rfl⟩ := CompatibleMember.of_read liftRead
    obtain ⟨observed, produced, outputRead⟩ := result
    have chosen : Readback.member (reflexive domain accepted.lifted) = observed := Option.some.inj produced
    subst observed
    exact ⟨domain, typed, pointValue, pointRead, accepted, (Option.some.inj outputRead).symm⟩
  · rintro ⟨domain, typed, pointValue, pointRead, accepted, rfl⟩
    rw [typed, pointRead, reflexivityRule_exact accepted]
    rfl

private theorem orElse_absent {A : Type (u+2)} (primary : Option A) :
    primary.orElse (fun _ => none) = primary := by
  cases primary <;> rfl

private theorem saved_absent {source : RawTerm}
    (code : reader.codes source = none) (member : reader.members source = none) : saved reader source = none := by
  change ((reader.codes source).map Readback.code).orElse (fun _ => (reader.members source).map Readback.member) = none
  rw [code, member]
  rfl

/-- With no saved replacements, a successful checked identity is
    exactly the primary rule on the actual child readings. -/
theorem readCode_memberIdentity_iff (depth : Nat) {type left right : RawTerm}
    (noCode : reader.codes (.memberIdentity type left right) = none)
    (noMember : reader.members (.memberIdentity type left right) = none)
    (output : CheckedCode host over (.memberIdentity type left right)) :
    readCode depth reader (.memberIdentity type left right) = some output ↔
      ∃ domain, readCode depth reader type = some domain ∧
        ∃ first, readMember depth reader left = some first ∧
          ∃ last, readMember depth reader right = some last ∧
            ∃ (lower : CompatibleMember domain first) (upper : CompatibleMember domain last),
              output = memberIdentityChecked domain lower.lifted upper.lifted := by
  unfold readCode
  rw [evaluate_identity_eq, saved_absent reader noCode noMember, orElse_absent]
  exact identityRule_iff _ _ _ output

/-- With no saved replacements, success of written reflexivity
    recovers the actual native conversion and exactly evaluated predicate. -/
theorem readMember_memberRefl_iff (depth : Nat) {type source : RawTerm}
    (noCode : reader.codes (.memberRefl type source) = none)
    (noMember : reader.members (.memberRefl type source) = none)
    (output : Reading host over (.memberRefl type source)) :
    readMember depth reader (.memberRefl type source) = some output ↔
      ∃ domain, readCode depth reader type = some domain ∧
        ∃ point, readMember depth reader source = some point ∧
          ∃ accepted : CompatibleMember domain point, output = reflexive domain accepted.lifted := by
  unfold readMember
  rw [evaluate_reflexivity_eq, saved_absent reader noCode noMember, orElse_absent]
  exact reflexivityRule_iff _ _ output


section Reindexing

variable {type source : RawTerm} {domain : CheckedCode host over type}
  {member : Reading host over source} (converted : Source member domain.code (Map.identityMap scope.total))

private theorem identity_parameter :
    (memberInPrefix over domain.code converted.member).thenMap (identityDomain domain).parameters = Map.identityMap P :=
  Map.equal_of_apply_eq (memberInPrefix_parameter over domain.code converted.member)

private theorem identity_value :
    (memberInPrefix over domain.code converted.member).thenMap (identityDomain domain).universal = member.universal :=
  (congrArg (fun map => map.thenMap (Russell.decoded.reindexFamilyMap domain.code.name).value)
    (identity_site_reads converted)).trans converted.universal_read

include converted in
/-- The converted native member is read at the written ordinary code,
    even when the earlier reading synthesized it at another presentation. -/
theorem convertedMember_over :
    member.universal.thenMap Russell.decoded.projection =
      (Map.identityMap P).thenMap (over.thenMap domain.code.name) := by
  let site := memberInPrefix over domain.code converted.member
  let shape := identityDomain domain
  exact (congrArg (fun map => map.thenMap Russell.decoded.projection) (identity_value converted).symm).trans
    ((congrArg site.thenMap shape.universal_over).trans
      (congrArg (fun map => map.thenMap (over.thenMap domain.code.name)) (identity_parameter converted)))

/-- The expected displayed code is the chosen predicate evaluated at the
    actual converted native value, in the actual displayed parameter context. -/
theorem expectedDisplayedCode_atMember :
    expectedDisplayedCode converted =
      domain.witness.apply (Map.identityMap P) member.universal (convertedMember_over converted) := by
  let site := memberInPrefix over domain.code converted.member
  let shape := identityDomain domain
  exact (shape.witness.apply_substitute site shape.parameters shape.universal shape.universal_over).symm.trans
    (predicate_agreement shape.witness domain.witness (site.thenMap shape.parameters) (Map.identityMap P)
      (site.thenMap shape.universal) member.universal
      (congrArg (PredicateAt.ofWitness domain.witness) (identity_parameter converted)) (identity_value converted) _ _)

variable {next : Scope.{u}} {Q : Context.{u}} {nextOver : Map Q next.total}
  (native : Map next.total scope.total) (shown : Map Q P)
  (square : shown.thenMap over = nextOver.thenMap native)
  {nextType nextSource : RawTerm} {nextDomain : CheckedCode host nextOver nextType}

/-- A successful code recheck retains the original predicate over the
    displayed projection to its earlier context. -/
theorem rechecked_predicate
    (checked : recheck native shown square domain nextType = some nextDomain) :
    PredicateAt.ofWitness nextDomain.witness (Map.identityMap Q) =
      PredicateAt.ofWitness domain.witness (shown.thenMap (Map.identityMap P)) := by
  classical
  unfold recheck at checked
  split at checked
  · cases checked
  · split at checked
    · cases Option.some.inj checked
      rfl
    · cases checked

/-- When weakening rechecks both written subterms, the expected displayed
    code reindexes along the displayed part of the commuting square. -/
theorem expectedDisplayedCode_weaken
    (checkedCode : recheck native shown square domain nextType = some nextDomain)
    (checkedMember : RawTerm.elaborate host next nextSource = some (Value.weaken native member.lexical))
    (newlyConverted : Source (member.weaken native shown square checkedMember) nextDomain.code (Map.identityMap next.total)) :
    expectedDisplayedCode newlyConverted = shown.thenMap (expectedDisplayedCode converted) := by
  let moved := member.weaken native shown square checkedMember
  have compares := predicate_agreement nextDomain.witness domain.witness (Map.identityMap Q)
    (shown.thenMap (Map.identityMap P)) moved.universal (shown.thenMap member.universal)
    (rechecked_predicate native shown square checkedCode) (member.weaken_universal native shown square checkedMember)
    (convertedMember_over newlyConverted) (congrArg shown.thenMap (convertedMember_over converted))
  exact (expectedDisplayedCode_atMember newlyConverted).trans (compares.trans
    ((domain.witness.apply_substitute shown (Map.identityMap P) member.universal (convertedMember_over converted)).trans
      (congrArg shown.thenMap (expectedDisplayedCode_atMember converted).symm)))

include converted in
/-- The ordinary names of the rechecked operand and annotation still
    agree. A source host can use this equality to provide its conversion. -/
theorem rechecked_ordinary_names
    (checkedCode : recheck native shown square domain nextType = some nextDomain)
    (checkedMember : RawTerm.elaborate host next nextSource = some (Value.weaken native member.lexical)) :
    (member.weaken native shown square checkedMember).ordinaryCode = nextDomain.code.name :=
  (congrArg native.thenMap (host.identity.sound converted.conversion)).trans
    (recheck_name native shown square domain nextType checkedCode).symm

namespace CompatibleMember

/-- Compatibility is retained by an actual source recheck and a
    compatible reindexing of the two chosen witnesses. -/
def weaken (accepted : CompatibleMember domain member)
    (checkedCode : recheck native shown square domain nextType = some nextDomain)
    (checkedMember : RawTerm.elaborate host next nextSource = some (Value.weaken native member.lexical))
    (newlyConverted : Source (member.weaken native shown square checkedMember) nextDomain.code (Map.identityMap next.total)) :
    CompatibleMember nextDomain (member.weaken native shown square checkedMember) :=
  ⟨newlyConverted, (congrArg shown.thenMap accepted.display).trans
    (expectedDisplayedCode_weaken accepted.converted native shown square checkedCode checkedMember newlyConverted).symm⟩

/-- A reflexive native conversion suffices after rechecking the
    transported ordinary names. -/
def weakenByReflexiveHost (accepted : CompatibleMember domain member)
    (checkedCode : recheck native shown square domain nextType = some nextDomain)
    (checkedMember : RawTerm.elaborate host next nextSource = some (Value.weaken native member.lexical))
    (reflexiveAt : host.identity.converts nextDomain.code.name nextDomain.code.name) :
    CompatibleMember nextDomain (member.weaken native shown square checkedMember) :=
  accepted.weaken native shown square checkedCode checkedMember
    ⟨(rechecked_ordinary_names accepted.converted native shown square checkedCode checkedMember).symm ▸ reflexiveAt⟩

end CompatibleMember
private theorem recheck_weakened_variable {index : Nat} (domain : CheckedCode host over (.variable index))
    (binding : ScopeWeakening scope next) (shown : Map Q P)
    (square : shown.thenMap over = nextOver.thenMap binding.map) :
    recheck binding.map shown square domain (.variable (index + binding.offset)) =
      some (domain.weaken binding shown square) := by
  classical
  let found := binding.variable_code domain.checked
  let chosen := Classical.choose found
  have certified := Classical.choose_spec found
  unfold recheck
  split
  · rename_i missing
    cases certified.1.symm.trans missing
  · rename_i actual read
    have same : actual = chosen := Option.some.inj (read.symm.trans certified.1)
    subst actual
    rw [dite_eq_left certified.2]
    rfl

namespace CompatibleMember

/-- A native binder or external opening preserves compatibility of
inherited variables. Both subterms use the original lexical weakening. -/
def weakenVariables {typeIndex memberIndex : Nat} {domain : CheckedCode host over (.variable typeIndex)}
    {member : Reading host over (.variable memberIndex)} (accepted : CompatibleMember domain member)
    (binding : ScopeWeakening scope next) (shown : Map Q P)
    (square : shown.thenMap over = nextOver.thenMap binding.map)
    (reflexiveAt : host.identity.converts (domain.weaken binding shown square).code.name
      (domain.weaken binding shown square).code.name) :
    CompatibleMember (domain.weaken binding shown square) (member.weakenVariable binding shown square) :=
  accepted.weakenByReflexiveHost binding.map shown square (recheck_weakened_variable domain binding shown square)
    (member.weakened_variable_checks binding) reflexiveAt

end CompatibleMember

end Reindexing

end
end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedScopedEvaluation
