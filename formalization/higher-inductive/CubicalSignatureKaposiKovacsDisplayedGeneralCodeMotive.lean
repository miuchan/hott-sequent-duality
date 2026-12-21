import CubicalSignatureKaposiKovacsDisplayedGeneralMotive

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedGeneralCodeMotive

open SignatureIdentityCompiler (Context Binder MotiveJudgement Expr)
open SignatureSurface (Term MemberAt)
open SignatureLexicalTypeClosure (Value)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsDisplayedLocalCodes (CheckedCode)
open SignatureKaposiKovacsDisplayedDecodedSpine (Reading)
open SignatureKaposiKovacsDisplayedTermIdentity (BasedRead readBased codeBeta_replay)
open SignatureKaposiKovacsDisplayedBetaReading (fromMotive from_motive_faces)
open SignatureKaposiKovacsDisplayedVaryingJ
  (binder relativePointed relativePointedMap pointPredicate liftedPoint liftedPoint_projects displayedPointed displayedPointedMap
   universalPredicates promoteWitness evaluateUniversal evaluate_universal_agrees)
open SignatureKaposiKovacsDisplayedDerivedJ (realizedMember_universal)
open SignatureKaposiKovacsDisplayedRulesJ (JointMotive jointMethod MotiveDisplay)
open SignatureKaposiKovacsDisplayedGeneralMotive (pullMotive pullMotiveMap)
open BoundSides (CubeSub)

universe u

noncomputable section

section Opening

variable {host : Host.{u}} {scope : Scope.{u}} {P : Context.{u}} {over : Map P scope.total}
  {written : RawTerm} (domain : CheckedCode host over written)

abbrev openedScope := scope.underMotive (binder domain)
abbrev openedDisplay := (displayedPointed domain).based

def openedErase : Map (openedDisplay domain) (openedScope domain).total :=
  (displayedPointedMap domain).basedMap.thenMap (relativePointedMap domain).basedMap

end Opening

section ArbitraryMotive

variable {host : Host.{u}} {scope : Scope.{u}} {P : Context.{u}} {over : Map P scope.total}
  {domainSource bodySource methodSource : RawTerm}
  (domain : CheckedCode host over domainSource)
  (body : CheckedCode host (scope := openedScope domain) (openedErase domain) bodySource)
  (method : Reading host over methodSource)
  (native : BasedRead host scope (binder domain) bodySource methodSource)

abbrev originalMotive := native.data.decoded.motive

abbrev relativeMotive := pullMotive (relativePointedMap domain) (originalMotive domain native)

abbrev relativeMotiveMap := pullMotiveMap (relativePointedMap domain) (originalMotive domain native)

abbrev Joint := JointMotive (relativePointed domain) (pointPredicate domain) (liftedPoint domain)
  (liftedPoint_projects domain) (relativeMotive domain native)

abbrev atReflexivity := jointMethod (relativePointed domain) (pointPredicate domain) (liftedPoint domain)
  (liftedPoint_projects domain) (relativeMotive domain native)

def atArgument : Map (Joint domain native) (openedDisplay domain) :=
  (relativeMotive domain native).over.pullbackProjection (displayedPointedMap domain).basedMap

def originalValue : Map (Joint domain native) (originalMotive domain native).total :=
  ((relativeMotive domain native).over.pullbackForget (displayedPointedMap domain).basedMap).thenMap
    (relativeMotiveMap domain native).values.value

def originalMember : Map (Joint domain native) Russell.decoded.{u}.total :=
  (originalValue domain native).thenMap (Russell.decoded.reindexFamilyMap native.data.code).value

abbrev shownCode := promoteWitness body.witness

theorem original_code : native.data.code = body.code.name :=
  native.code_exact.trans (congrArg Term.name (Option.some.inj (native.codeAt.symm.trans body.checked)))

def endpointPredicate : Map (Joint domain native) (universalPredicates.{u}).family.total :=
  (atArgument domain native).thenMap (shownCode domain body)

theorem evaluation_fits :
    (originalMember domain native).thenMap Russell.decoded.projection =
      (endpointPredicate domain body native).thenMap (universalPredicates.{u}).family.projection := by
  apply Map.equal_of_apply_eq
  intro d input
  let path := input.val.1
  let raw := (originalValue domain native).apply input
  have based : raw.1 = (openedErase domain).apply path :=
    input.val.2.property.trans (congrArg (relativePointedMap domain).basedMap.apply input.property)
  have names := congrArg (fun map => map.apply raw.1) (original_code domain body native)
  have shown := congrArg (fun map => map.apply path) body.witness.over
  exact names.trans ((congrArg body.code.name.apply based).trans shown.symm)

/-- The display is computed at each real motive value in its own
opened context, including the whole native and displayed proof. -/
def predicateCode : Map (Joint domain native) russellUniverse.{u} :=
  evaluateUniversal (endpointPredicate domain body native) (originalMember domain native)
    (evaluation_fits domain body native)

abbrev predicate := Russell.decodeFibrant (predicateCode domain body native)

abbrev methodCode := (atReflexivity domain native).thenMap (predicateCode domain body native)

private abbrev readMember {X : Context.{u}} (code : Map X russellUniverse.{u}) :=
  (Russell.decoded.reindexFamilyMap code).value

theorem transported_member_read {X : Context.{u}} {original checked : Map X russellUniverse.{u}}
    (same : original = checked) (member : MemberAt original) :
    (show MemberAt checked from same ▸ member).term.name.thenMap (readMember checked) =
      member.term.name.thenMap (readMember original) := by
  cases same
  rfl

theorem member_universe_chart {X Y : Context.{u}} (change : Map X Y) (code : Map Y russellUniverse.{u})
    (selected : Map X (Russell.decodeFibrant code).family.total)
    (projects : ∀ {d} (entry : X.At d), (selected.apply entry).1 = change.apply entry) :
    (SignatureLexical.member change code selected projects).term.name.thenMap (readMember (change.thenMap code)) =
      selected.thenMap (readMember code) := by
  let member := SignatureLexical.member change code selected projects
  have reads : member.term.name.thenMap (SignatureLexical.decodedMap change code).value = selected :=
    Map.equal_of_apply_eq fun entry => SignatureLexical.member_reads change code selected projects entry
  exact (congrArg member.term.name.thenMap (realizedMember_universal change code).symm).trans
    (congrArg (fun map => map.thenMap (readMember code)) reads)

private theorem based_method_name {X : Context.{u}} {bound : Binder X}
    {term : Term bound.scope russellUniverse.{u}} {actual : Map X russellUniverse.{u}} {input : MemberAt actual}
    {data : MotiveJudgement bound} {bodyExpr : Expr data.code} {methodExpr : Expr data.method}
    (prepared : SignatureSurface.Binding.motive host.identity bound term (.member actual input) =
      some ⟨data, bodyExpr, methodExpr⟩) :
    data.method.thenMap (readMember data.code) = input.term.name.thenMap (readMember actual) := by
  unfold SignatureSurface.Binding.motive at prepared
  change (host.identity.member (expected := bound.refl.thenMap term.name) input).bind _ = _ at prepared
  obtain ⟨converted, found, ready⟩ := Option.bind_eq_some_iff.mp prepared
  cases Option.some.inj ready
  obtain ⟨ct, same⟩ := (host.identity.member_eq_some input converted).mp found
  exact (congrArg converted.term.name.thenMap (realizedMember_universal bound.refl term.name)).trans
    ((congrArg (fun value : MemberAt (bound.refl.thenMap term.name) =>
        value.term.name.thenMap (readMember (bound.refl.thenMap term.name))) same).trans
      (transported_member_read (host.identity.sound ct) input))

theorem method_native_read :
    (atReflexivity domain native).thenMap (originalMember domain native) = method.universal := by
  have found : (RawTerm.elaborate host scope methodSource).bind Value.eraseCore =
      some (.member method.ordinaryCode method.ordinaryMember) :=
    Option.bind_eq_some_iff.mpr ⟨method.lexical, method.checked, method.erases⟩
  have exactMethod := Option.some.inj (native.methodAt.symm.trans found)
  have prepared := native.prepared
  rw [exactMethod] at prepared
  have selected : (atReflexivity domain native).thenMap (originalMember domain native) =
      over.thenMap (method.ordinaryMember.term.name.thenMap (readMember method.ordinaryCode)) :=
    congrArg over.thenMap (based_method_name prepared)
  have read : method.ordinaryMember.term.name.thenMap (readMember method.ordinaryCode) =
      method.term.name.thenMap (readMember method.code.name) :=
    (congrArg method.ordinaryMember.term.name.thenMap (realizedMember_universal method.change method.code.name)).symm.trans
      (congrArg (fun map => map.thenMap (readMember method.code.name)) method.ordinary_reads)
  exact selected.trans ((congrArg over.thenMap read).trans method.universal_reads.symm)

theorem at_reflexivity_predicate :
    (atReflexivity domain native).thenMap (endpointPredicate domain body native) =
      (displayedPointed domain).reflexivity.thenMap (shownCode domain body) := rfl

/-- At the actual method, specializing the open predicate uses exactly
the original native value read from that method. -/
theorem method_code_evaluates :
    methodCode domain body native =
      evaluateUniversal ((displayedPointed domain).reflexivity.thenMap (shownCode domain body)) method.universal
        (by
          rw [← method_native_read domain method native, ← at_reflexivity_predicate domain body native]
          exact congrArg (atReflexivity domain native).thenMap (evaluation_fits domain body native)) :=
  evaluate_universal_agrees (at_reflexivity_predicate domain body native) (method_native_read domain method native)
    (congrArg (atReflexivity domain native).thenMap (evaluation_fits domain body native)) _

variable (compatible : method.displayedCode = methodCode domain body native)

private def methodSection : MemberAt (methodCode domain body native) :=
  compatible ▸ method.displayedMember

/-- Install the actual displayed method at the specialized code. The
annotation on the reflexive value need not be a raw expression. -/
def displayedMethod : Map P (predicate domain body native).family.total :=
  (methodSection domain body method native compatible).term.name.thenMap
    (SignatureLexical.decodedMap (atReflexivity domain native) (predicateCode domain body native)).value

theorem displayed_method_value :
    (displayedMethod domain body method native compatible).thenMap (readMember (predicateCode domain body native)) =
      method.displayedMember.term.name.thenMap (readMember method.displayedCode) :=
  (congrArg (methodSection domain body method native compatible).term.name.thenMap
    (realizedMember_universal (atReflexivity domain native) (predicateCode domain body native))).trans
      (transported_member_read compatible method.displayedMember)

theorem displayed_method_at : (displayedMethod domain body method native compatible).thenMap
    (predicate domain body native).family.projection = atReflexivity domain native := by
  apply Map.equal_of_apply_eq
  intro d entry
  let change := atReflexivity domain native
  let member :=  methodSection domain body method native compatible
  let decode := SignatureLexical.decodedMap change (predicateCode domain body native)
  exact (decode.over (member.term.name.apply entry)).trans (congrArg change.apply (member.atParameter entry))

/-- A checked opened body at any syntax supplies a dependent motive
and its real method in the chosen displayed context. -/
def display : MotiveDisplay (relativePointed domain) (pointPredicate domain) (liftedPoint domain)
    (liftedPoint_projects domain) (relativeMotive domain native) :=
  ⟨predicate domain body native, displayedMethod domain body method native compatible,
    fun entry => congrArg (fun map => map.apply entry) (displayed_method_at domain body method native compatible)⟩

/-- A successful display depends only on the original checked motive
and the result of comparing its specialization to the actual method. -/
structure Checked where
  native : BasedRead host scope (binder domain) bodySource methodSource
  compatible : method.displayedCode = methodCode domain body native

/-- Read the native premises and compare the displayed method with
the code computed from the checked motive at reflexivity. -/
def check : Option (Checked domain body method) := by
  classical
  exact do
    let native ← readBased host scope (binder domain) bodySource methodSource
    if compatible : method.displayedCode = methodCode domain body native then
      some ⟨native, compatible⟩
    else none

namespace Checked

variable {domain body method} (selected : Checked domain body method)

theorem replay : check domain body method = some selected := by
  rcases selected with ⟨native, compatible⟩
  simp only [check, Option.bind_eq_bind, native.replay, Option.bind_some, dite_eq_left compatible]

abbrev displayed := display domain body method selected.native selected.compatible

/-- Eliminate at the whole displayed argument, which need not be
reflexive or even come from the original method's context. -/
def eliminate {E : Context.{u}} (argument : Map E (openedDisplay domain)) :
    Map E selected.displayed.totalMotive.total :=
  argument.thenMap selected.displayed.totalMotive.eliminateMap

/-- Evaluation and forgetting the display commute with arbitrary
substitution of the complete opened argument. -/
theorem eliminate_projects {E : Context.{u}} (argument : Map E (openedDisplay domain)) :
    ((selected.eliminate argument).thenMap selected.displayed.motiveProjection.values.value).thenMap
      (relativeMotiveMap domain selected.native).values.value =
      (argument.thenMap (openedErase domain)).thenMap (originalMotive domain selected.native).eliminateMap := by
  apply Map.equal_of_apply_eq
  intro d input
  let relative := relativeMotiveMap domain selected.native
  let argumentAt := argument.apply input
  exact (congrArg relative.values.value.apply (selected.displayed.motiveProjection.eliminate argumentAt)).trans
    (relative.eliminate ((displayedPointedMap domain).basedMap.apply argumentAt))

/-- Compute the full displayed propositional computation at the
original method, for any checked opened body. -/
def betaFrame :=
  let native := selected.native
  let change := relativePointedMap domain
  let compared := relativeMotiveMap domain native
  let lift := (originalMotive domain native).over.pullbackLift change.basedMap
  fromMotive native.data over change compared lift native.body native.converted
    (codeBeta_replay domain.checked native) selected.displayed

def beta : Reading host over (.codeBeta domainSource bodySource methodSource) :=
  selected.betaFrame.reading

theorem beta_checks : RawTerm.elaborate host scope (.codeBeta domainSource bodySource methodSource) =
    some selected.beta.lexical := selected.beta.checked

theorem beta_faces {d : Nat} (entry : P.At d) (side : Bool) :
    selected.displayed.family.family.total.restrict ((selected.betaFrame.encoded.apply entry).2.value)
      (CubeSub.close side) = (selected.displayed.totalMotive.betaLine.endpoint side).apply entry :=
  from_motive_faces _ _ _ _ _ _ _ _ _ entry side

end Checked

def readBeta : Option (Reading host over (.codeBeta domainSource bodySource methodSource)) :=
  (check domain body method).map Checked.beta

theorem read_beta_replays (selected : Checked domain body method) :
    readBeta domain body method = some selected.beta := by
  unfold readBeta
  rw [selected.replay]
  rfl

end ArbitraryMotive

end
end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedGeneralCodeMotive
