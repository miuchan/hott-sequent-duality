import CubicalSignatureComputationScopeReindex
import CubicalSignatureKaposiKovacsDisplayedInfinitaryOrigin

namespace NatCubical.Glue.Sections.SignatureLexicalChartReindex

open SignatureIdentityCompiler (Context)
open SignatureSurface (MemberAt Synthesized Term)
open SignatureLexicalTypeClosure (TypeAt TypeForm Value)
open SignatureLargeApplication (Over weakenTerm externalArgument externalArgument_at)
open SignatureExternalProducts (Argument)
open SignatureComputationScopeReindex (Aligned ScopeMap)

universe u

noncomputable section

variable {Γ Δ : Context.{u}}

/-- Observe the named point in the universal decoded family, independently
of its expression and of its inferred lexical type presentation. -/
def observeMember {code : Map Γ russellUniverse.{u}} (member : MemberAt code) :
    Map Γ Russell.decoded.total :=
  member.term.name.thenMap (Russell.decoded.reindexFamilyMap code).value

theorem decodedMap_observe (change : Map Δ Γ) (code : Map Γ russellUniverse.{u}) :
    (SignatureLexical.decodedMap change code).value.thenMap (Russell.decoded.reindexFamilyMap code).value =
      (Russell.decoded.reindexFamilyMap (change.thenMap code)).value := by
  apply Map.equal_of_apply_eq
  intro d value
  let universeFamily : Fibrant.{u+1,u} russellUniverse.{u} := ⟨Russell.decoded, Russell.decodedKan⟩
  let agreement := congrArg Fibrant.family (universeFamily.reindex_compose code change)
  exact Sigma.ext (congrArg code.apply ((SignatureLexical.decodedMap change code).over value))
    ((Russell.decodeFibrant code).family.realizedMap_value change agreement value)

theorem observe_lift (change : Map Δ Γ) (code : Map Γ russellUniverse.{u})
    (selected : Map Δ (Russell.decodeFibrant code).family.total)
    (over : ∀ {d} (parameter : Δ.At d), (selected.apply parameter).1 = change.apply parameter) :
    observeMember (SignatureLexical.member change code selected over) =
      selected.thenMap (Russell.decoded.reindexFamilyMap code).value := by
  apply Map.equal_of_apply_eq
  intro d parameter
  let member := SignatureLexical.member change code selected over
  have named := congrArg (fun map => map.apply (member.term.name.apply parameter)) (decodedMap_observe change code)
  exact named.symm.trans (congrArg (Russell.decoded.reindexFamilyMap code).value.apply
    (SignatureLexical.member_reads change code selected over parameter))

theorem observe_weaken (change : Map Δ Γ) {code : Map Γ russellUniverse.{u}} (member : MemberAt code) :
    observeMember (SignatureLexical.member change code (change.thenMap member.term.name)
      fun parameter => member.atParameter (change.apply parameter)) =
      change.thenMap (observeMember member) :=
  (observe_lift _ _ _ _).trans (Map.equal_of_apply_eq fun _ => rfl)

/-- A member chart retains both the transported Russell code and the
whole named member, including all cube restrictions. -/
structure MemberChart (change : Map Δ Γ) {code : Map Γ russellUniverse.{u}} {shifted : Map Δ russellUniverse.{u}}
    (old : MemberAt code) (next : MemberAt shifted) : Prop where
  code_exact : shifted = change.thenMap code
  observed : observeMember next = change.thenMap (observeMember old)

theorem member_name_of_observe {code : Map Γ russellUniverse.{u}}
    (old next : MemberAt code) (observed : observeMember old = observeMember next) :
    old.term.name = next.term.name := by
  apply Map.equal_of_apply_eq
  intro d parameter
  apply (Russell.decoded.reindexLift code).ext
  · exact (old.atParameter parameter).trans (next.atParameter parameter).symm
  · exact congrArg (fun map => map.apply parameter) observed

/-- The universal chart is sufficient to recover the actual evaluation
map after the canonical transport. The term's syntax can differ. -/
theorem MemberChart.recovers (change : Map Δ Γ) {code : Map Γ russellUniverse.{u}}
    {shifted : Map Δ russellUniverse.{u}} {old : MemberAt code} {next : MemberAt shifted}
    (chart : MemberChart change old next) :
    (show MemberAt (change.thenMap code) from chart.code_exact ▸ next).term.name =
      (SignatureLexical.member change code (change.thenMap old.term.name)
        fun parameter => old.atParameter (change.apply parameter)).term.name := by
  rcases chart with ⟨rfl, observed⟩
  exact member_name_of_observe _ _ (observed.trans (observe_weaken change old).symm)

private theorem erase_bound_member_name {X : Context.{u}} (code : Term X russellUniverse.{u})
    (parameters : Map Γ X) (term : Term Γ (Russell.decodeFibrant code.name).family.total)
    (fits : Over (Russell.decodeFibrant code.name).family.projection parameters term)
    {readCode : Map Γ russellUniverse.{u}} {readMember : MemberAt readCode}
    (selected : (Value.bound ⟨X, .decoded code, parameters⟩ term fits).eraseCore =
      some (.member readCode readMember)) :
    readCode = parameters.thenMap code.name ∧
      observeMember readMember = term.name.thenMap (Russell.decoded.reindexFamilyMap code.name).value := by
  change some (Synthesized.member (parameters.thenMap code.name) (SignatureLexical.member parameters code.name term.name fits)) =
    some (Synthesized.member readCode readMember) at selected
  cases Option.some.inj selected
  exact ⟨rfl, observe_lift _ _ _ _⟩

/-- Erasing a weakened value preserves the native member chart, both
for ordinary reflections and for members read at a historical type. -/
theorem eraseCore_weaken_member (change : Map Δ Γ) {value : Value Γ}
    {code : Map Γ russellUniverse.{u}} {member : MemberAt code}
    (read : value.eraseCore = some (.member code member)) :
    ∃ (shifted : Map Δ russellUniverse.{u}) (next : MemberAt shifted),
      (value.weaken change).eraseCore = some (.member shifted next) ∧ MemberChart change member next := by
  cases value with
  | core entry =>
    have exactEntry : entry = .member code member := Option.some.inj read
    subst entry
    exact ⟨_, _, rfl, rfl, observe_weaken change member⟩
  | bound type term fits =>
    rcases type with ⟨base, formation, parameters⟩
    cases formation with
    | decoded expected =>
      have before := erase_bound_member_name expected parameters term fits read
      let next := SignatureLexical.member (change.thenMap parameters) expected.name
        (change.thenMap term.name) (fun point => fits (change.apply point))
      have after := observe_lift (change.thenMap parameters) expected.name (change.thenMap term.name)
        (fun point => fits (change.apply point))
      refine ⟨_, next, rfl, ?_, ?_⟩
      · exact (Map.equal_of_apply_eq fun _ => rfl).trans (congrArg change.thenMap before.1.symm)
      · exact after.trans ((Map.equal_of_apply_eq fun _ => rfl).trans (congrArg change.thenMap before.2.symm))
    | universeType | codeIdentity _ _ | inductiveProduct _ _ | externalProduct _ _ =>
      cases read

section Bound

open SignatureLargeFormations (Formed)

/-- Two actual bound values read the same historical formation with
parameters and computed terms agreeing along the new context map. -/
inductive BoundChart (change : Map Δ Γ) : Value Γ → Value Δ → Prop where
  | same {X : Context.{u}} {formation : TypeForm X}
      {prior : Map Γ X} {later : Map Δ X}
      {old : Term Γ formation.formed.total} {next : Term Δ formation.formed.total}
      {oldAt : Over formation.formed.projection prior old}
      {nextAt : Over formation.formed.projection later next}
      (parameters : later = change.thenMap prior) (named : next.name = change.thenMap old.name) :
      BoundChart change (.bound ⟨X, formation, prior⟩ old oldAt)
        (.bound ⟨X, formation, later⟩ next nextAt)

theorem BoundChart.identity (type : TypeAt Γ)
    (term : Term Γ type.formation.formed.total)
    (over : Over type.formation.formed.projection type.parameters term) :
    BoundChart (Map.identityMap Γ) (.bound type term over) (.bound type term over) := by
  cases type
  exact .same (Map.equal_of_apply_eq fun _ => rfl) (Map.equal_of_apply_eq fun _ => rfl)

theorem BoundChart.weaken (change : Map Δ Γ) (type : TypeAt Γ)
    (term : Term Γ type.formation.formed.total)
    (over : Over type.formation.formed.projection type.parameters term) :
    BoundChart change (.bound type term over) ((Value.bound type term over).weaken change) := by
  cases type
  exact .same (nextAt := fun point => over (change.apply point)) rfl rfl

/-- The two independently checked historical product cuts compute
the same name when both input names do. -/
theorem apply_named {X : Context.{u}} {domain : Fibrant.{u+1,u} X}
    (change : Map Δ Γ) (body : Formed domain.family.total) {prior : Map Γ X} {later : Map Δ X}
    (old : Term Γ (Formed.product domain body).total) (next : Term Δ (Formed.product domain body).total)
    (oldAt : Over (Formed.product domain body).projection prior old)
    (nextAt : Over (Formed.product domain body).projection later next)
    (argument : Term Γ domain.family.total) (supplied : Term Δ domain.family.total)
    (argumentAt : Over domain.family.projection prior argument)
    (suppliedAt : Over domain.family.projection later supplied)
    (functionName : next.name = change.thenMap old.name)
    (argumentName : supplied.name = change.thenMap argument.name) :
    (SignatureLargeApplication.apply later body next nextAt supplied suppliedAt).name =
      change.thenMap (SignatureLargeApplication.apply prior body old oldAt argument argumentAt).name := by
  cases body <;> apply Map.equal_of_apply_eq <;> intro d point <;>
    exact DependentProduct.evaluate_eq (congrArg (fun map => map.apply point) functionName)
      (congrArg (fun map => map.apply point) argumentName)
      ((suppliedAt point).trans (nextAt point).symm)
      ((argumentAt (change.apply point)).trans (oldAt (change.apply point)).symm)

theorem BoundChart.externalLargeApply (change : Map Δ Γ) (first next : SignatureExternalProducts.Host.{u})
    {X : Context.{u}} (domain : Fibrant.{u+1,u} X) (body : TypeForm domain.family.total)
    {prior : Map Γ X} {later : Map Δ X}
    {old : Term Γ (TypeForm.externalProduct domain body).formed.total}
    {new : Term Δ (TypeForm.externalProduct domain body).formed.total}
    {oldAt : Over (TypeForm.externalProduct domain body).formed.projection prior old}
    {newAt : Over (TypeForm.externalProduct domain body).formed.projection later new}
    (linked : BoundChart change (.bound ⟨X, .externalProduct domain body, prior⟩ old oldAt)
      (.bound ⟨X, .externalProduct domain body, later⟩ new newAt))
    {token : Nat} {argument : Argument (domain.reindex prior)} {supplied : Argument (domain.reindex later)}
    (firstRead : first.argument Γ (domain.reindex prior) token = some argument)
    (nextRead : next.argument Δ (domain.reindex later) token = some supplied)
    (argumentName : (externalArgument later domain supplied).name =
      change.thenMap (externalArgument prior domain argument).name) :
    ∃ oldResult newResult,
      Value.externalLargeApply first (.bound ⟨X, .externalProduct domain body, prior⟩ old oldAt) token = some oldResult ∧
      Value.externalLargeApply next (.bound ⟨X, .externalProduct domain body, later⟩ new newAt) token = some newResult ∧
      BoundChart change oldResult newResult := by
  cases linked with
  | same parameters functionName =>
    let oldArgument := externalArgument prior domain argument
    let newArgument := externalArgument later domain supplied
    let oldFits : Over domain.family.projection prior oldArgument := externalArgument_at prior domain argument
    let newFits : Over domain.family.projection later newArgument := externalArgument_at later domain supplied
    let oldAt := ‹Over (TypeForm.externalProduct domain body).formed.projection prior old›
    let newAt := ‹Over (TypeForm.externalProduct domain body).formed.projection later new›
    refine ⟨Value.applyAt prior body old oldAt oldArgument oldFits,
      Value.applyAt later body new newAt newArgument newFits, ?_, ?_, ?_⟩
    · exact (Value.externalLargeApply_product_iff first prior domain body old oldAt token _).mpr
        ⟨argument, firstRead, rfl⟩
    · exact (Value.externalLargeApply_product_iff next later domain body new newAt token _).mpr
        ⟨supplied, nextRead, rfl⟩
    · exact .same
        (oldAt := SignatureLargeApplication.apply_at prior body.formed old oldAt oldArgument oldFits)
        (nextAt := SignatureLargeApplication.apply_at later body.formed new newAt newArgument newFits)
        argumentName
        (apply_named change body.formed old new oldAt newAt oldArgument newArgument oldFits newFits
          functionName argumentName)

theorem BoundChart.read_member (change : Map Δ Γ) {value : Value Γ} {shifted : Value Δ}
    (linked : BoundChart change value shifted) {code : Map Γ russellUniverse.{u}} {member : MemberAt code}
    (read : value.eraseCore = some (.member code member)) :
    ∃ (actual : Map Δ russellUniverse.{u}) (next : MemberAt actual),
      shifted.eraseCore = some (.member actual next) ∧ MemberChart change member next := by
  cases linked with
  | @same X formation prior later old next oldAt nextAt parameter term =>
    cases formation with
    | decoded expected =>
      have before := erase_bound_member_name expected prior old oldAt read
      let memberAt := SignatureLexical.member later expected.name next.name nextAt
      refine ⟨_, memberAt, rfl, ?_, ?_⟩
      · exact (congrArg (fun map => map.thenMap expected.name) parameter).trans
          ((Map.equal_of_apply_eq fun _ => rfl).trans (congrArg change.thenMap before.1.symm))
      · exact (observe_lift later expected.name next.name nextAt).trans
          ((congrArg (fun map => map.thenMap (Russell.decoded.reindexFamilyMap expected.name).value) term).trans
            ((Map.equal_of_apply_eq fun _ => rfl).trans (congrArg change.thenMap before.2.symm)))
    | universeType | codeIdentity _ _ | inductiveProduct _ _ | externalProduct _ _ =>
      cases read

end Bound

section Arguments

open SignatureKaposiKovacsSyntax.ExternalTheory (pullArgument pulledArgument_over)

variable {X : Context.{u}} (change : Map Δ Γ) (domain : Fibrant.{u+1,u} X)
  (prior : Map Γ X) (argument : Argument (domain.reindex prior))

/-- A represented external host can transport the section it already
checked, with no new choice of an argument or type. -/
def cartesianArgument : Argument (domain.reindex (change.thenMap prior)) :=
  domain.reindex_compose prior change ▸ pullArgument change argument

private theorem projection_of_argument_cast {base : Context.{u}} {a b : Fibrant.{u+1,u} base}
    (same : a = b) (read : Argument a) {d : Nat} (point : base.At d) :
    (show Argument b from same ▸ read).term.name.apply point =
      cast (congrArg (fun family => family.family.total.At d) same) (read.term.name.apply point) := by
  cases same
  rfl

/-- The actual transported host argument projects to the old
argument evaluated under the context change. -/
theorem cartesianArgument_named :
    (externalArgument (change.thenMap prior) domain (cartesianArgument change domain prior argument)).name =
      change.thenMap (externalArgument prior domain argument).name := by
  apply Map.equal_of_apply_eq
  intro d point
  let baseMap := (domain.family.reindexFamilyMap prior).value
  let liftMap := ((domain.reindex prior).family.reindexFamilyMap change).value
  let localRead := pullArgument change argument
  let same := domain.reindex_compose prior change
  have both (value : ((domain.reindex prior).reindex change).family.total.At d) :
      (domain.family.reindexFamilyMap (change.thenMap prior)).value.apply
        (cast (congrArg (fun family => family.family.total.At d) same) value) =
      baseMap.apply (liftMap.apply value) := by
    rfl
  exact (congrArg (domain.family.reindexFamilyMap (change.thenMap prior)).value.apply
    (projection_of_argument_cast same localRead point)).trans
    ((both (localRead.term.name.apply point)).trans (congrArg baseMap.apply
      (congrArg (fun map => map.apply point) (pulledArgument_over change argument))))

end Arguments

section NativeReplay

open PrincipalMatching PrincipalMatching.DecodedConstructors
open LedgerIteration
open SignatureComputationScopes (State)
open SignatureComputationScopeReindex (ValueRelation)
open SignatureCompleteTerms (Raw OutputReader Supplier)
open SignatureCompleteSignature (termAdapter)

universe m

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {signature : InterleavedSignature J} (registry : HeadResolution.Registry signature)
  {domains : Signature.Domains signature.lower} {Y : Diagram.{m,m,m} J}
  {rows : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (signature.lower.profile C) Y}
  (environment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,u} domains rows)
  (external : SignatureExternalProducts.Host.{u}) (full : FullTarget rows (domains.templates C))
  (supplier : Supplier registry environment Value) (output : OutputReader environment Value)

set_option hygiene false in
local notation "Check" => SignatureCompleteTerms.elaborateWithOutput registry environment external full supplier
  (termAdapter environment.localCompiler.identity external) output

/-- The ordinary variable rule rechecks at the same source index in
an actual aligned native environment, for any certificate output reader. -/
theorem local_rechecks {agrees : ValueRelation.{u}} {old next : State.{u} Value}
    (scope : ScopeMap agrees old next) {index : Nat} {selected : Value old.context}
    (checked : Check old.context old.locals (.localVar index) = some selected) :
    ∃ actual, Check next.context next.locals (.localVar index) = some actual ∧
      agrees scope.change selected actual :=
  scope.locals.lookup checked

variable (nextExternal : SignatureExternalProducts.Host.{u})

set_option hygiene false in
local notation "CheckNext" => SignatureCompleteTerms.elaborateWithOutput registry environment nextExternal full supplier
  (termAdapter environment.localCompiler.identity nextExternal) output

/-- This is the checked native large-external syntax, including the
real child recheck and the two host reads at the actual parameter maps. -/
theorem externalLargeApply_rechecks (change : Map Δ Γ) (locals : List (Value Γ)) (shifted : List (Value Δ))
    (function : Raw registry) {token : Nat} {X : Context.{u}} (domain : Fibrant.{u+1,u} X)
    (body : TypeForm domain.family.total) {prior : Map Γ X} {later : Map Δ X}
    {old : Term Γ (TypeForm.externalProduct domain body).formed.total}
    {new : Term Δ (TypeForm.externalProduct domain body).formed.total}
    {oldAt : Over (TypeForm.externalProduct domain body).formed.projection prior old}
    {newAt : Over (TypeForm.externalProduct domain body).formed.projection later new}
    (oldRead : Check Γ locals function = some (.bound ⟨X, .externalProduct domain body, prior⟩ old oldAt))
    (newRead : CheckNext Δ shifted function = some (.bound ⟨X, .externalProduct domain body, later⟩ new newAt))
    (linked : BoundChart change (.bound ⟨X, .externalProduct domain body, prior⟩ old oldAt)
      (.bound ⟨X, .externalProduct domain body, later⟩ new newAt))
    {argument : Argument (domain.reindex prior)} {supplied : Argument (domain.reindex later)}
    (readArgument : external.argument Γ (domain.reindex prior) token = some argument)
    (newArgument : nextExternal.argument Δ (domain.reindex later) token = some supplied)
    (sameArgument : (externalArgument later domain supplied).name =
      change.thenMap (externalArgument prior domain argument).name) :
    ∃ before after,
      Check Γ locals (.externalLargeApply function token) = some before ∧
      CheckNext Δ shifted (.externalLargeApply function token) = some after ∧
      BoundChart change before after := by
  obtain ⟨before, after, nativeOld, nativeNext, result⟩ :=
    linked.externalLargeApply change external nextExternal domain body readArgument newArgument sameArgument
  refine ⟨before, after, ?_, ?_, result⟩
  · change (Check Γ locals function).bind (fun term => Value.externalLargeApply external term token) = _
    rw [oldRead, Option.bind_some]
    exact nativeOld
  · change (CheckNext Δ shifted function).bind (fun term => Value.externalLargeApply nextExternal term token) = _
    rw [newRead, Option.bind_some]
    exact nativeNext

end NativeReplay

section SmallExternal

open SignatureExternalProducts (Product)

variable {X : Context.{u}}
  (change : Map Δ Γ) (product : Product X) (prior : Map Γ X) (later : Map Δ X)

/-- The original decoded small function is determined by its universal
observation and the original parameter read. -/
theorem MemberChart.atOrigin {code : Map X russellUniverse.{u}}
    {old : MemberAt (prior.thenMap code)} {next : MemberAt (later.thenMap code)}
    (parameters : later = change.thenMap prior) (chart : MemberChart change old next) :
    next.term.name.thenMap (SignatureLexical.decodedMap later code).value =
      change.thenMap (old.term.name.thenMap (SignatureLexical.decodedMap prior code).value) := by
  apply Map.equal_of_apply_eq
  intro d point
  let previous := old.term.name.apply (change.apply point)
  let current := next.term.name.apply point
  let oldRead := SignatureLexical.decodedMap prior code
  let newRead := SignatureLexical.decodedMap later code
  apply (Russell.decoded.reindexLift code).ext
  · exact ((newRead.over current).trans (congrArg later.apply (next.atParameter point))).trans
      ((congrArg (fun map => map.apply point) parameters).trans
        ((oldRead.over previous).trans (congrArg prior.apply (old.atParameter (change.apply point)))).symm)
  · exact (congrArg (fun map => map.apply current) (decodedMap_observe later code)).trans
      ((congrArg (fun map => map.apply point) chart.observed).trans
        (congrArg (fun map => map.apply previous) (decodedMap_observe prior code)).symm)

private theorem observe_original_result {Γ X : Context.{u}}
    (product : Product X) (parameters : Map Γ X) (argument : Argument (product.domain.reindex parameters))
    (value : MemberAt (argument.term.name.thenMap (product.reindex parameters).body.name)) :
    observeMember value =
      (product.originalResult parameters argument value).thenMap (Russell.decoded.reindexFamilyMap product.body.name).value := by
  apply Map.equal_of_apply_eq
  intro d point
  let outer := (product.domain.family.reindexFamilyMap parameters).value
  let lifted := (SignatureLexical.decodedMap argument.term.name (product.reindex parameters).body.name).value.apply
    (value.term.name.apply point)
  have bodyReads := congrArg (fun map => map.apply lifted) (decodedMap_observe outer product.body.name)
  have resultReads := congrArg (fun map => map.apply (value.term.name.apply point))
    (decodedMap_observe argument.term.name (product.reindex parameters).body.name)
  exact resultReads.symm.trans bodyReads.symm

/-- Small products commute after applying the Cartesian isomorphism
of their original Π formation. This uses the actual function and
argument names and retains the exact dependent result code. -/
theorem smallApplyAlong_chart
    (parameters : later = change.thenMap prior)
    (old : MemberAt (prior.thenMap product.form.name))
    (next : MemberAt (later.thenMap product.form.name))
    (functionChart : MemberChart change old next)
    (argument : Argument (product.domain.reindex prior)) (supplied : Argument (product.domain.reindex later))
    (named : product.originalArgument later supplied =
      change.thenMap (product.originalArgument prior argument)) :
    MemberChart change (product.applyAlong prior old argument) (product.applyAlong later next supplied) := by
  have projected := functionChart.atOrigin change prior later parameters
  have fn : product.originalFunction later next = change.thenMap (product.originalFunction prior old) :=
    (congrArg (fun map => map.thenMap product.encodeNative) projected).trans (Map.equal_of_apply_eq fun _ => rfl)
  constructor
  · exact (congrArg (fun map => map.thenMap product.body.name) named).trans (Map.equal_of_apply_eq fun _ => rfl)
  · rw [observe_original_result product later supplied, observe_original_result product prior argument]
    apply Map.equal_of_apply_eq
    intro d point
    let observe := (Russell.decoded.reindexFamilyMap product.body.name).value
    apply congrArg observe.apply
    exact (product.applyAlong_projected later next supplied point).trans
      ((DependentProduct.evaluate_eq (congrArg (fun map => map.apply point) fn)
        (congrArg (fun map => map.apply point) named)
        (product.originalApplication_fits later next supplied point)
        (product.originalApplication_fits prior old argument (change.apply point))).trans
          (product.applyAlong_projected prior old argument (change.apply point)).symm)

end SmallExternal

end
end NatCubical.Glue.Sections.SignatureLexicalChartReindex
