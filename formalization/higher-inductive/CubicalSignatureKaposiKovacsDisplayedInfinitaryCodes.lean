import CubicalSignatureKaposiKovacsDisplayedLocalCodes
import CubicalSignatureKaposiKovacsDisplayedExternalSection

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedInfinitaryCodes

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term MemberAt)
open SignatureKaposiKovacsSyntax
open SignatureKaposiKovacsDisplayedLocalCodes (CodeWitness CheckedCode)
open SignatureKaposiKovacsDisplayedRules (predicatesFor predicateSectionFor predicateCodeFor)
open SignatureLargeFormations (Formed)
open SignatureKaposiKovacsDisplayedExternal
open SignatureExternalProducts (Argument)
open SignatureLexicalTypeClosure (Value)

universe u

/-- Abstract actual small code values on elements of the original
    Russell code, retaining that exact code as the carrier. -/
noncomputable def abstractWitness {Δ : Context.{u}} (code : Map Δ russellUniverse.{u})
    (predicate : Map (Russell.decodeFibrant code).family.total russellUniverse.{u}) : CodeWitness code where
  context := Δ
  code := code
  predicate := (predicateSectionFor code predicate).value
  over := Map.equal_of_apply_eq fun point => congrArg code.apply ((predicateSectionFor code predicate).projects point)

/-- Evaluating an abstracted predicate uses the very same original
    decoded element, including when its parameter was substituted. -/
theorem abstractWitness_apply {Δ Ω : Context.{u}} (code : Map Δ russellUniverse.{u})
    (predicate : Map (Russell.decodeFibrant code).family.total russellUniverse.{u})
    (parameter : Map Ω Δ) (member : Map Ω (Russell.decodeFibrant code).family.total)
    (over : member.thenMap (Russell.decodeFibrant code).family.projection = parameter) :
    (abstractWitness code predicate).apply parameter
      (member.thenMap (Russell.decoded.reindexFamilyMap code).value)
      (congrArg (fun map => map.thenMap code) over) = member.thenMap predicate := by
  let decoded := Russell.decodeFibrant code
  let output := Formed.universeFamily decoded.family.total
  let witness := abstractWitness code predicate
  let original := member.thenMap (Russell.decoded.reindexFamilyMap code).value
  let agrees : original.thenMap Russell.decoded.projection = parameter.thenMap code :=
    congrArg (fun map => map.thenMap code) over
  let paired := witness.argument parameter original agrees
  let read := (decoded.family.reindexFamilyMap (predicatesFor code).family.projection).value
  apply Map.equal_of_apply_eq
  intro d point
  let prepared := paired.apply point
  have underlying : read.apply prepared = member.apply point := by
    apply (Russell.decoded.reindexLift code).ext
    · change parameter.apply point = (decoded.family.projection.apply (member.apply point))
      exact (congrArg (fun map => map.apply point) over).symm
    · exact congrArg (fun map => map.apply point) (witness.argument_reads parameter original agrees)
  change (predicateCodeFor code).apply prepared = predicate.apply (member.apply point)
  exact congrArg Sigma.snd (DependentProduct.evaluate_eq (a := decoded.family.projection)
    (b := output.family.projection)
    (first := prepared.1) (next := (predicateSectionFor code predicate).value.apply (parameter.apply point))
    rfl underlying rfl (congrArg (fun map => map.apply point) over))

section Product

variable {scope : Scope.{u}} {Δ : Context.{u}} (over : Map Δ scope.total)
  (domain : Fibrant.{u+1,u} scope.base)
  (body : Term (scope.underExternal domain).total russellUniverse.{u})

noncomputable abbrev sourceCode := (smallProduct (domain := domain) body).form
noncomputable abbrev productCode : Map Δ russellUniverse.{u} := over.thenMap (sourceCode domain body).name
noncomputable abbrev bodyCode : Map (arguments scope domain over).family.total russellUniverse.{u} :=
  (retain scope domain over).value.thenMap body.name

noncomputable abbrev FunctionContext := (Russell.decodeFibrant (productCode over domain body)).family.total

noncomputable abbrev functionParameter : Map (FunctionContext over domain body) Δ :=
  (Russell.decodeFibrant (productCode over domain body)).family.projection

noncomputable abbrev sourceParameter := (functionParameter over domain body).thenMap over

private noncomputable def genericFunction : Map (FunctionContext over domain body)
    (Russell.decodeFibrant (sourceCode domain body).name).family.total :=
  (SignatureLexical.decodedMap over (sourceCode domain body).name).value

/-- Evaluate the generic *original* small product at each external
    argument. No displayed method has yet been chosen. -/
noncomputable def evaluation : Evaluation (domain := domain) (sourceParameter over domain body) (.decoded body) :=
  smallEvaluation body (genericFunction over domain body)
    (SignatureLexical.decodedMap over (sourceCode domain body).name).over

noncomputable abbrev BodyContext := Evaluation.BodySite (domain := domain) (sourceParameter over domain body)
  (SignatureLexicalTypeClosure.TypeForm.decoded body).formed

private noncomputable def bodyParameters : Map (BodyContext over domain body) (arguments scope domain over).family.total :=
  let bodyProjection := (Russell.decodeFibrant body.name).family.projection
  (bodyProjection.pullbackProjection (retain scope domain (sourceParameter over domain body)).value).thenMap
    (changeArguments scope domain over (functionParameter over domain body))

private noncomputable def oldValue : Map (BodyContext over domain body) Russell.decoded.{u}.total :=
  let bodyProjection := (Russell.decodeFibrant body.name).family.projection
  (bodyProjection.pullbackForget (retain scope domain (sourceParameter over domain body)).value).thenMap
    (Russell.decoded.reindexFamilyMap body.name).value

private theorem bodyAlignment : (oldValue over domain body).thenMap Russell.decoded.projection =
    (bodyParameters over domain body).thenMap (bodyCode over domain body) := by
  apply Map.equal_of_apply_eq
  intro d point
  have fromPullback : (Russell.decodeFibrant body.name).family.projection.apply point.val.2 =
      (retain scope domain (sourceParameter over domain body)).value.apply point.val.1 := point.property
  have transport := congrArg (fun map => map.apply point.val.1)
    (change_arguments_source scope domain over (functionParameter over domain body))
  exact congrArg body.name.apply (fromPullback.trans transport.symm)

variable (bodyWitness : CodeWitness (bodyCode over domain body))

noncomputable def bodyPredicateCode : Map (BodyContext over domain body) russellUniverse.{u} :=
  bodyWitness.apply (bodyParameters over domain body) (oldValue over domain body) (bodyAlignment over domain body)

/-- The small body predicate applies the recursively read code witness
    to the actual value returned by the generic underlying function. -/
noncomputable def bodyPredicate : Fibrant.{u+1,u} (BodyContext over domain body) :=
  Russell.decodeFibrant (bodyPredicateCode over domain body bodyWitness)

noncomputable def display : Fibrant.{u+1,u} (FunctionContext over domain body) :=
  (evaluation over domain body).smallDisplay (bodyPredicate over domain body bodyWitness)

noncomputable def displayedCode : Map (FunctionContext over domain body) russellUniverse.{u} :=
  (display over domain body bodyWitness).classify

theorem displayed_decodes : Russell.decodeFibrant (displayedCode over domain body bodyWitness) =
    display over domain body bodyWitness := Russell.decodeFibrant_classify _

/-- The actual displayed code for the original checked product. Its
    computation is determined by the one recursive body code witness. -/
noncomputable def productWitness : CodeWitness (productCode over domain body) :=
  abstractWitness (productCode over domain body) (displayedCode over domain body bodyWitness)

section Application

variable {Ω : Context.{u}} (function : Map Ω (FunctionContext over domain body))

/-- The product predicate at a given original function coordinate,
    read through the normal `CodeWitness` application. -/
noncomputable def productPredicateAt : Map Ω russellUniverse.{u} :=
  (productWitness over domain body bodyWitness).apply
    (function.thenMap (functionParameter over domain body))
    (function.thenMap (Russell.decoded.reindexFamilyMap (productCode over domain body)).value) rfl

theorem product_predicate_reads : productPredicateAt over domain body bodyWitness function =
    function.thenMap (displayedCode over domain body bodyWitness) :=
  abstractWitness_apply _ _ _ _ rfl

theorem product_predicate_decodes : Russell.decodeFibrant (productPredicateAt over domain body bodyWitness function) =
    (display over domain body bodyWitness).reindex function := by
  rw [product_predicate_reads]
  exact (Russell.decodeFibrant_reindex (displayedCode over domain body bodyWitness) function).symm.trans
    (congrArg (fun witness => witness.reindex function) (displayed_decodes over domain body bodyWitness))

variable (given : MemberAt (productPredicateAt over domain body bodyWitness function))
  (argument : Argument domain)

private noncomputable def actualProductMap :
    FamilyMap (Russell.decodeFibrant (productPredicateAt over domain body bodyWitness function)).family.projection
      (display over domain body bodyWitness).family.projection function :=
  (display over domain body bodyWitness).family.realizedMap function
    (congrArg Fibrant.family (product_predicate_decodes over domain body bodyWitness function).symm)

noncomputable def applicationBase : Map (FunctionContext over domain body) (BodyContext over domain body) :=
  (evaluation over domain body).smallApplicationBase argument

noncomputable def applicationCode : Map Ω russellUniverse.{u} :=
  (function.thenMap (applicationBase over domain body argument)).thenMap (bodyPredicateCode over domain body bodyWitness)

theorem application_decodes : Russell.decodeFibrant (applicationCode over domain body bodyWitness function argument) =
    (bodyPredicate over domain body bodyWitness).reindex (function.thenMap (applicationBase over domain body argument)) :=
  (Russell.decodeFibrant_reindex _ _).symm

/-- Projecting the original body value of this application recovers
    the actual section read from the external base. -/
theorem applied_ordinary_argument :
    let projection := (Russell.decodeFibrant body.name).family.projection
    (applicationBase over domain body argument).thenMap
      ((projection.pullbackForget (retain scope domain (sourceParameter over domain body)).value).thenMap projection) =
        (sourceParameter over domain body).thenMap (sourceArgument scope domain argument).term.name := by
  apply Map.equal_of_apply_eq
  intro d point
  let selected := localArgument scope domain (sourceParameter over domain body) argument
  exact ((evaluation over domain body).atArgument (selected.term.name.apply point)).trans
    (congrArg (fun map => map.apply point) (local_argument scope domain (sourceParameter over domain body) argument))

/-- At the checked external argument the result is the recursive body
    predicate at the actual value of the original small function. -/
theorem application_code_reads :
    let site := function.thenMap (applicationBase over domain body argument)
    applicationCode over domain body bodyWitness function argument =
      bodyWitness.apply (site.thenMap (bodyParameters over domain body)) (site.thenMap (oldValue over domain body))
        (congrArg site.thenMap (bodyAlignment over domain body)) :=
  (bodyWitness.apply_substitute _ _ _ (bodyAlignment over domain body)).symm

noncomputable def appliedValue : Map Ω (bodyPredicate over domain body bodyWitness).family.total :=
  (given.term.name.thenMap (actualProductMap over domain body bodyWitness function).value).thenMap
    ((evaluation over domain body).smallApplyValue (bodyPredicate over domain body bodyWitness) argument)

theorem applied_value_at : (appliedValue over domain body bodyWitness function given argument).thenMap
    (bodyPredicate over domain body bodyWitness).family.projection =
      function.thenMap (applicationBase over domain body argument) := by
  let original := actualProductMap over domain body bodyWitness function
  let retained := given.term.name.thenMap original.value
  have known : retained.thenMap (display over domain body bodyWitness).family.projection = function :=
    Map.equal_of_apply_eq (fun point => (original.over (given.term.name.apply point)).trans
      (congrArg function.apply (given.atParameter point)))
  exact (congrArg retained.thenMap
      ((evaluation over domain body).small_apply_value_at (bodyPredicate over domain body bodyWitness) argument)).trans
    (congrArg (fun map => map.thenMap (applicationBase over domain body argument)) known)

/-- Application produces a member of the exact decoded code returned
    by the body witness. The chosen fibres are carried by Cartesian lift. -/
noncomputable def apply : MemberAt (applicationCode over domain body bodyWitness function argument) :=
  SignatureLexical.member (function.thenMap (applicationBase over domain body argument))
    (bodyPredicateCode over domain body bodyWitness) (appliedValue over domain body bodyWitness function given argument)
    (fun point => congrArg (fun map => map.apply point) (applied_value_at over domain body bodyWitness function given argument))

theorem apply_reads :
    (apply over domain body bodyWitness function given argument).term.name.thenMap
      (SignatureLexical.decodedMap (function.thenMap (applicationBase over domain body argument))
        (bodyPredicateCode over domain body bodyWitness)).value =
    appliedValue over domain body bodyWitness function given argument :=
  Map.equal_of_apply_eq (fun point => SignatureLexical.member_reads _ _ _
    (fun earlier => congrArg (fun map => map.apply earlier)
      (applied_value_at over domain body bodyWitness function given argument)) point)

end Application

end Product

section CheckedSource

variable {host : Host.{u}} {scope : Scope.{u}} {Δ : Context.{u}} (over : Map Δ scope.total)
  {domain : Fibrant.{u+1,u} scope.base} {token : Nat}
  (external : host.external.type scope.base token = some domain) {written : RawTerm}
  (checkedBody : CheckedCode host (scope := scope.underExternal domain) (retain scope domain over).value written)

include external in
theorem product_checks : RawTerm.code host scope (.infinitaryProduct token written) =
    some (sourceCode domain checkedBody.code) := by
  have accepted := (RawTerm.infinitary_product_iff host scope token written _).mpr
    ⟨domain, external, checkedBody.code, checkedBody.checked, rfl⟩
  change ((RawTerm.elaborate host scope (.infinitaryProduct token written)).bind Host.asCode) = _
  rw [accepted]
  rfl

noncomputable def compile : CheckedCode host (scope := scope) over (.infinitaryProduct token written) :=
  ⟨sourceCode domain checkedBody.code, product_checks over external checkedBody,
    productWitness over domain checkedBody.code checkedBody.witness⟩

end CheckedSource

end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedInfinitaryCodes
