import CubicalSignatureNativeRawMemberProof
import CubicalSignatureNativeRawLocalizedElaboration

namespace NatCubical.Glue.Sections.SignatureNativeReflexiveJInput

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureSurface (MemberAt Synthesized)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureLexicalTypeClosure (Value)
open SignatureLexicalReflexivityRecheck (memberIdentity memberReflexivity member_cube)
open SignatureKaposiKovacsDisplayedTermIdentity (JRead readJ)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixExpressions (Morphism totals indices projection)
open SignatureNativePrefixArityLimits (pathMorphism constantMorphism)
open SignatureNativePrefixSourceIdentity (CodeRead)
open SignatureNativePrefixTermExpressions (Member reflexivity reflexivity_checked reflexivity_face reflexivity_observes)
open SignatureNativePrefixMemberJSource (Center Selected memberJ_exact)
open SignatureNativePrefixResolvedMemberJCall (center accepted RepresentedProof)
open SignatureNativeRawMemberProof (endpoint_selected)
open SignatureNativeRawMemberElimination (AtMotive)
open SignatureNativeRawLocalizedElaboration (Checked)

universe u

noncomputable section

section Kernel

variable {Γ : Context.{u}} {code : Map Γ russellUniverse.{u}} {atPoint : MemberAt code}
  {host : SignatureSurface.Host.{u}} {endpoint proof : Synthesized Γ}

/-- The original kernel-selected whole proof is the weakened point if
    the checked endpoint and written proof are reflexive. -/
private theorem selected_cube (chosen : Selected atPoint host endpoint proof)
    (sameEndpoint : chosen.reached = atPoint)
    (sameProof : proof = .member (memberIdentity code atPoint).code (memberReflexivity code atPoint))
    {d : Nat} (parameter : Γ.At d) :
    (chosen.arguments.identity.apply parameter).path =
      (Russell.decodeFibrant code).family.total.restrict (atPoint.term.name.apply parameter) CubeSub.weaken := by
  subst proof
  rcases chosen with ⟨rawCode, rawPoint, atEndpoint, reached, converted, rawProofCode, rawProof, atProof, path, checked⟩
  change reached = atPoint at sameEndpoint
  subst reached
  cases atProof
  have same : path = memberReflexivity code atPoint := ((host.member_eq_some _ _).mp checked).2
  cases same
  exact (Selected.path_cube _ parameter).trans (member_cube code atPoint parameter)

end Kernel

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}
  {domain point motive method : RawTerm} (type : CodeRead host site domain) (source : Member host site point)
  (typed : source.index = type.index) {converted : MemberAt type.code.name}
  (selected : host.atMember type.code source.lexical = some converted)

abbrev start := source.endpoint type selected (fun X => congrArg (fun arrow => arrow.map X) typed)

abbrev written (domain point motive method : RawTerm) : RawTerm :=
  .memberJ domain point motive method point (.memberRefl domain point)

variable (call : JRead host scope (center type (start type source typed selected)).start
  motive method point (.memberRefl domain point))

private theorem proof_cube (X : P.models.Obj) {d : Nat} (parameter : (site.input.space X).At d) :
    (((accepted type (start type source typed selected) call).selected.arguments.identity.apply ((site.chart X).apply parameter)).path) =
      (Russell.decodeFibrant type.code.name).family.total.restrict
        (converted.term.name.apply ((site.chart X).apply parameter)) CubeSub.weaken := by
  let chosen := (accepted type (start type source typed selected) call).selected
  have sameEndpoint : chosen.reached = converted := Option.some.inj
    ((endpoint_selected type (start type source typed selected) call source).symm.trans selected)
  have sameProof := call.proofAt
  rw [reflexivity_checked type source selected] at sameProof
  exact selected_cube chosen sameEndpoint (Option.some.inj sameProof).symm ((site.chart X).apply parameter)

/-- Derive the native input of the actual dependent J from its written
    reflexivity proof. No separate compact-proof reader is required. -/
def represented : RepresentedProof type (start type source typed selected) call where
  native := reflexivity source
  lower := Morphism.ext (funext fun X => reflexivity_face source X false)
  index := Morphism.ext (funext fun X => Map.equal_of_apply_eq fun parameter =>
    (((projection P.paths).map X).natural ((source.native.map X).apply parameter) CubeSub.weaken).symm.trans
      (congrArg (fun move : Morphism site.input (indices P.paths) =>
        (indices P.paths).space X |>.restrict ((move.map X).apply parameter) CubeSub.weaken) typed))
  reads X {_} parameter := (reflexivity_observes type source selected X parameter).symm.trans
    (congrArg ((Russell.decoded.reindexFamilyMap type.code.name).value.apply)
      ((member_cube type.code.name converted ((site.chart X).apply parameter)).trans
        (proof_cube type source typed selected call X parameter).symm))

theorem read_proof : SignatureNativeRawMemberElimination.readProof type (start type source typed selected) call (reflexivity source) =
    some (represented type source typed selected call) :=
  SignatureNativeRawMemberElimination.readProof_replays type (start type source typed selected) call
    (represented type source typed selected call)

private theorem center_unique (first next : Center host scope domain point) : first = next := by
  cases first with
  | mk firstCode firstAt firstMember firstRead =>
    cases next with
    | mk nextCode nextAt nextMember nextRead =>
      cases Option.some.inj (firstAt.symm.trans nextAt)
      cases Option.some.inj (firstRead.symm.trans nextRead)
      rfl

/-- One success of the original outer J recovers the actual kernel call
    at the represented center and the strict native reflexive input. -/
theorem from_success {outcome : Value scope.total}
    (checked : RawTerm.elaborate host scope (written domain point motive method) = some outcome) :
    ∃ call : JRead host scope (center type (start type source typed selected)).start motive method point (.memberRefl domain point),
      readJ host scope (center type (start type source typed selected)).start motive method point (.memberRefl domain point) = some call ∧
      (.core call.result.output : Value scope.total) = outcome ∧
      SignatureNativeRawMemberElimination.readProof type (start type source typed selected) call (reflexivity source) =
        some (represented type source typed selected call) := by
  obtain ⟨found, _, same⟩ := memberJ_exact.mp checked
  rcases found with ⟨original, kernel⟩
  have sameCenter := center_unique original (center type (start type source typed selected))
  cases sameCenter
  exact ⟨kernel, kernel.replay, same, read_proof type source typed selected kernel⟩

variable (prepared : AtMotive (motive := motive) (method := method) type (start type source typed selected))

/-- Evaluate the original dependent motive by the existing localized J
    construction, with the native proof obtained from the written point. -/
def elaborate : Option (Checked (first := point) (motive := motive) (method := method) (last := point)
    (proof := .memberRefl domain point) type) :=
  (readJ host scope (center type (start type source typed selected)).start motive method point (.memberRefl domain point)).map
    fun checked => ⟨start type source typed selected, checked, prepared, represented type source typed selected checked⟩

theorem elaborate_exact {outcome : Value scope.total}
    (checked : RawTerm.elaborate host scope (written domain point motive method) = some outcome) :
    ∃ answer, elaborate type source typed selected prepared = some answer ∧ answer.original.output = outcome := by
  obtain ⟨original, read, same, _⟩ := from_success type source typed selected checked
  refine ⟨⟨start type source typed selected, original, prepared, represented type source typed selected original⟩, ?_, same⟩
  rw [elaborate, read]
  rfl

end
end NatCubical.Glue.Sections.SignatureNativeReflexiveJInput
