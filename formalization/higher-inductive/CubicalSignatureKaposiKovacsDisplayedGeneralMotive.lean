import CubicalSignatureKaposiKovacsDisplayedProofMotive
import CubicalSignatureKaposiKovacsDisplayedUniversalWitness
import CubicalSignatureKaposiKovacsDisplayedBetaReadingGeometry

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedGeneralMotive

open SignatureIdentityCompiler (Context Binder MotiveJudgement Expr)
open SignatureSurface (Term MemberAt Synthesized)
open SignatureLexicalTypeClosure (Value)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsDisplayedLocalCodes (CheckedCode)
open SignatureKaposiKovacsDisplayedSmallIdentity (LiftedMember)
open SignatureKaposiKovacsDisplayedDecodedSpine (Reading)
open SignatureKaposiKovacsDisplayedTermIdentity (BasedRead readBased memberBeta_replay)
open SignatureKaposiKovacsDisplayedDerivedJ
  (binder relativePointed relativePointedMap pointPredicate displayedPointed displayedPointedMap realizedMember_universal)
open SignatureKaposiKovacsDisplayedProofMotive (opened displayedOpening eraseOpening)
open SignatureKaposiKovacsDisplayedRulesJ (JointMotive jointMethod MotiveDisplay)
open SignatureKaposiKovacsDisplayedVaryingJ
  (universalPredicates promoteWitness evaluateUniversal evaluate_universal_agrees)
open SignatureKaposiKovacsDisplayedBetaReading (fromMotive from_motive_faces)
open BasedIdentity (PointedFamily PointedMap Motive MotiveMap)
open BoundSides (CubeSub)

universe u

noncomputable section

section Pullback

variable {X Y : Context.{u}} {before : PointedFamily.{u+1,u+1} X}
  {after : PointedFamily.{u+1,u+1} Y} {native : Map Y X}
  (base : PointedMap after before native) (original : Motive.{u+1,u+1,u+1} before)

/-- Pull a based motive through a pointed map, with the chosen
composition and method. This applies to every native motive code. -/
def pullMotive : Motive.{u+1,u+1,u+1} after where
  total := original.over.pullback base.basedMap
  over := original.over.pullbackProjection base.basedMap
  kan := (original.over.pullbackLift base.basedMap).liftKan original.kan
  method := {
    apply entry := ⟨(after.reflValue entry, original.method.apply (native.apply entry)),
      (original.atMethod _).trans (base.refl entry).symm⟩
    natural entry sub := Subtype.ext (Prod.ext (after.reflexivity.natural entry sub)
      ((original.method.natural (native.apply entry) sub).trans
        (congrArg original.method.apply (native.natural entry sub)))) }
  atMethod _ := rfl

def pullMotiveMap : MotiveMap base (pullMotive base original) original :=
  ⟨original.over.pullbackFamilyMap base.basedMap,
   (original.over.pullbackLift base.basedMap).liftKan_preserves original.kan, fun _ => rfl⟩

end Pullback

section ArbitraryMotive

variable {host : Host.{u}} {scope : Scope.{u}} {P : Context.{u}} {over : Map P scope.total}
  {domainSource pointSource bodySource methodSource : RawTerm}
  (domain : CheckedCode host over domainSource)
  (point : LiftedMember over domain.code domain.witness host pointSource)
  (body : CheckedCode host (scope := opened domain point) (eraseOpening domain point) bodySource)
  (method : Reading host over methodSource)
  (native : BasedRead host scope (binder domain point) bodySource methodSource)

abbrev originalMotive := native.data.decoded.motive

abbrev relativeMotive := pullMotive (relativePointedMap domain point) (originalMotive domain point native)

abbrev relativeMotiveMap := pullMotiveMap (relativePointedMap domain point) (originalMotive domain point native)

private theorem liftAt {d : Nat} (entry : P.At d) :
    (pointPredicate domain).family.projection.apply (point.lift.apply entry) =
      (relativePointed domain point).point.apply entry :=
  congrArg (fun map => map.apply entry) point.projects

abbrev Joint := JointMotive (relativePointed domain point) (pointPredicate domain) point.lift
  (liftAt domain point) (relativeMotive domain point native)

abbrev atReflexivity := jointMethod (relativePointed domain point) (pointPredicate domain) point.lift
  (liftAt domain point) (relativeMotive domain point native)

def atArgument : Map (Joint domain point native) (displayedOpening domain point) :=
  (relativeMotive domain point native).over.pullbackProjection (displayedPointedMap domain point).basedMap

def originalValue : Map (Joint domain point native) (originalMotive domain point native).total :=
  ((relativeMotive domain point native).over.pullbackForget (displayedPointedMap domain point).basedMap).thenMap
    (relativeMotiveMap domain point native).values.value

def originalMember : Map (Joint domain point native) Russell.decoded.{u}.total :=
  (originalValue domain point native).thenMap (Russell.decoded.reindexFamilyMap native.data.code).value

abbrev shownCode := promoteWitness body.witness

theorem original_code : native.data.code = body.code.name :=
  native.code_exact.trans (congrArg Term.name (Option.some.inj (native.codeAt.symm.trans body.checked)))

def endpointPredicate : Map (Joint domain point native) (universalPredicates.{u}).family.total :=
  (atArgument domain point native).thenMap (shownCode domain point body)

theorem evaluation_fits :
    (originalMember domain point native).thenMap Russell.decoded.projection =
      (endpointPredicate domain point body native).thenMap (universalPredicates.{u}).family.projection := by
  apply Map.equal_of_apply_eq
  intro d input
  let path := input.val.1
  let raw := (originalValue domain point native).apply input
  have based : raw.1 = (eraseOpening domain point).apply path :=
    input.val.2.property.trans (congrArg (relativePointedMap domain point).basedMap.apply input.property)
  have names := congrArg (fun map => map.apply raw.1) (original_code domain point body native)
  have shown := congrArg (fun map => map.apply path) body.witness.over
  exact names.trans ((congrArg body.code.name.apply based).trans shown.symm)

/-- The display is computed at each real motive value in its own
opened context, including the whole native and displayed proof. -/
def predicateCode : Map (Joint domain point native) russellUniverse.{u} :=
  evaluateUniversal (endpointPredicate domain point body native) (originalMember domain point native)
    (evaluation_fits domain point body native)

abbrev predicate := Russell.decodeFibrant (predicateCode domain point body native)

abbrev methodCode := (atReflexivity domain point native).thenMap (predicateCode domain point body native)

private abbrev readMember {X : Context.{u}} (code : Map X russellUniverse.{u}) :=
  (Russell.decoded.reindexFamilyMap code).value

private theorem transported_method {X : Context.{u}} {original checked : Map X russellUniverse.{u}}
    (same : original = checked) (member : MemberAt original) :
    (show MemberAt checked from same ▸ member).term.name.thenMap (readMember checked) =
      member.term.name.thenMap (readMember original) := by
  cases same
  rfl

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
      (transported_method (host.identity.sound ct) input))

theorem method_native_read :
    (atReflexivity domain point native).thenMap (originalMember domain point native) = method.universal := by
  have found : (RawTerm.elaborate host scope methodSource).bind Value.eraseCore =
      some (.member method.ordinaryCode method.ordinaryMember) :=
    Option.bind_eq_some_iff.mpr ⟨method.lexical, method.checked, method.erases⟩
  have exactMethod := Option.some.inj (native.methodAt.symm.trans found)
  have prepared := native.prepared
  rw [exactMethod] at prepared
  have selected : (atReflexivity domain point native).thenMap (originalMember domain point native) =
      over.thenMap (method.ordinaryMember.term.name.thenMap (readMember method.ordinaryCode)) :=
    congrArg over.thenMap (based_method_name prepared)
  have read : method.ordinaryMember.term.name.thenMap (readMember method.ordinaryCode) =
      method.term.name.thenMap (readMember method.code.name) :=
    (congrArg method.ordinaryMember.term.name.thenMap (realizedMember_universal method.change method.code.name)).symm.trans
      (congrArg (fun map => map.thenMap (readMember method.code.name)) method.ordinary_reads)
  exact selected.trans ((congrArg over.thenMap read).trans method.universal_reads.symm)

theorem at_reflexivity_predicate :
    (atReflexivity domain point native).thenMap (endpointPredicate domain point body native) =
      (displayedPointed domain point).reflexivity.thenMap (shownCode domain point body) := rfl

/-- At the actual method, specializing the open predicate uses exactly
the original native value read from that method. -/
theorem method_code_evaluates :
    methodCode domain point body native =
      evaluateUniversal ((displayedPointed domain point).reflexivity.thenMap (shownCode domain point body)) method.universal
        (by
          rw [← method_native_read domain point method native, ← at_reflexivity_predicate domain point body native]
          exact congrArg (atReflexivity domain point native).thenMap (evaluation_fits domain point body native)) :=
  evaluate_universal_agrees (at_reflexivity_predicate domain point body native) (method_native_read domain point method native)
    (congrArg (atReflexivity domain point native).thenMap (evaluation_fits domain point body native)) _

variable (compatible : method.displayedCode = methodCode domain point body native)

private def methodSection : MemberAt (methodCode domain point body native) :=
  compatible ▸ method.displayedMember

/-- Install the actual displayed method at the specialized code. The
annotation on the reflexive value need not be a raw expression. -/
def displayedMethod : Map P (predicate domain point body native).family.total :=
  (methodSection domain point body method native compatible).term.name.thenMap
    (SignatureLexical.decodedMap (atReflexivity domain point native) (predicateCode domain point body native)).value

theorem displayed_method_at : (displayedMethod domain point body method native compatible).thenMap
    (predicate domain point body native).family.projection = atReflexivity domain point native := by
  apply Map.equal_of_apply_eq
  intro d entry
  let change := atReflexivity domain point native
  let member :=  methodSection domain point body method native compatible
  let decode := SignatureLexical.decodedMap change (predicateCode domain point body native)
  exact (decode.over (member.term.name.apply entry)).trans (congrArg change.apply (member.atParameter entry))

/-- A checked opened body at any syntax supplies a dependent motive
and its real method in the chosen displayed context. -/
def display : MotiveDisplay (relativePointed domain point) (pointPredicate domain) point.lift
    (liftAt domain point) (relativeMotive domain point native) :=
  ⟨predicate domain point body native, displayedMethod domain point body method native compatible,
    fun entry => congrArg (fun map => map.apply entry) (displayed_method_at domain point body method native compatible)⟩

/-- A successful display depends only on the original checked motive
and the result of comparing its specialization to the actual method. -/
structure Checked where
  native : BasedRead host scope (binder domain point) bodySource methodSource
  compatible : method.displayedCode = methodCode domain point body native

/-- Read the native premises and test the exact displayed method code.
Neither operation inspects the spelling of the opened motive. -/
def check : Option (Checked domain point body method) := by
  classical
  exact do
    let native ← readBased host scope (binder domain point) bodySource methodSource
    if compatible : method.displayedCode = methodCode domain point body native then
      some ⟨native, compatible⟩
    else none

namespace Checked

variable {domain point body method} (selected : Checked domain point body method)

theorem replay : check domain point body method = some selected := by
  rcases selected with ⟨native, compatible⟩
  simp only [check, Option.bind_eq_bind, native.replay, Option.bind_some, dite_eq_left compatible]

abbrev displayed := display domain point body method selected.native selected.compatible

/-- Eliminate at the whole displayed argument, which need not be
reflexive or even come from the original method's context. -/
def eliminate {E : Context.{u}} (argument : Map E (displayedOpening domain point)) :
    Map E selected.displayed.totalMotive.total :=
  argument.thenMap selected.displayed.totalMotive.eliminateMap

/-- Evaluation and forgetting the display commute with arbitrary
substitution of the complete opened argument. -/
theorem eliminate_projects {E : Context.{u}} (argument : Map E (displayedOpening domain point)) :
    ((selected.eliminate argument).thenMap selected.displayed.motiveProjection.values.value).thenMap
      (relativeMotiveMap domain point selected.native).values.value =
      (argument.thenMap (eraseOpening domain point)).thenMap (originalMotive domain point selected.native).eliminateMap := by
  apply Map.equal_of_apply_eq
  intro d input
  let relative := relativeMotiveMap domain point selected.native
  let argumentAt := argument.apply input
  exact (congrArg relative.values.value.apply (selected.displayed.motiveProjection.eliminate argumentAt)).trans
    (relative.eliminate ((displayedPointedMap domain point).basedMap.apply argumentAt))

/-- Compute the full displayed propositional computation at the
original method, for any checked opened body. -/
def betaFrame :=
  let native := selected.native
  let change := relativePointedMap domain point
  let compared := relativeMotiveMap domain point native
  let lift := (originalMotive domain point native).over.pullbackLift change.basedMap
  fromMotive native.data over change compared lift native.body native.converted
    (memberBeta_replay domain.checked point.reads native) selected.displayed

def beta : Reading host over (.memberBeta domainSource pointSource bodySource methodSource) :=
  selected.betaFrame.reading

theorem beta_checks : RawTerm.elaborate host scope (.memberBeta domainSource pointSource bodySource methodSource) =
    some selected.beta.lexical := selected.beta.checked

theorem beta_faces {d : Nat} (entry : P.At d) (side : Bool) :
    selected.displayed.family.family.total.restrict ((selected.betaFrame.encoded.apply entry).2.value)
      (CubeSub.close side) = (selected.displayed.totalMotive.betaLine.endpoint side).apply entry :=
  from_motive_faces _ _ _ _ _ _ _ _ _ entry side

end Checked

def readBeta : Option (Reading host over (.memberBeta domainSource pointSource bodySource methodSource)) :=
  (check domain point body method).map Checked.beta

theorem read_beta_replays (selected : Checked domain point body method) :
    readBeta domain point body method = some selected.beta := by
  unfold readBeta
  rw [selected.replay]
  rfl

end ArbitraryMotive
end
end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedGeneralMotive
