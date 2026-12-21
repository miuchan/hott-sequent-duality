import CubicalSignatureKaposiKovacsDisplayedPositiveField
import CubicalSignatureKaposiKovacsDisplayedExternalField

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedProductRecursion

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term)
open SignatureKaposiKovacsSyntax
open SignatureLexicalTypeClosure (TypeForm TypeAt Value)
open SignatureLargeFormations (Formed)
open SignatureKaposiKovacsDisplayedTelescope (FieldContext baseProjection)

universe u

variable {host : Host.{u}} {scope : Scope.{u}} {P Q : Context.{u}} {over : Map P scope.total}

/-- The original value and the displayed parameter at which its
    predicate must be formed. These are separate contextual maps. -/
structure ValueOver (formation : TypeForm scope.total) (over : Map P scope.total) (Q : Context.{u}) where
  prior : Map Q P
  value : Map Q formation.formed.total
  agrees : value.thenMap formation.formed.projection = prior.thenMap over

/-- The generic original declaration coordinate, in its actual paired
    space with the preceding displayed record. -/
noncomputable def fieldValue (formation : TypeForm scope.total) (over : Map P scope.total) :
    ValueOver formation over (FieldContext formation over) where
  prior := (baseProjection formation).pullbackProjection over
  value := ((baseProjection formation).pullbackForget over).thenMap (Value.boundTerm (TypeAt.here formation)).name
  agrees := by
    apply Map.equal_of_apply_eq
    intro d point
    exact (Value.boundTerm_over (TypeAt.here formation) point.val.2).trans point.property

/-- The codomain is interpreted on the entire pullback of the original
    type along the lifted argument scope. Its generic old value is retained. -/
noncomputable def genericValue (formation : TypeForm scope.total) (over : Map P scope.total) :
    ValueOver formation over (formation.formed.projection.pullback over) where
  prior := formation.formed.projection.pullbackProjection over
  value := formation.formed.projection.pullbackForget over
  agrees := Map.equal_of_apply_eq fun point => point.property

/-- Recover the tree of actual type readings before executing the
    displayed rules. This carries source data and no displayed predicates. -/
inductive Recipe (host : Host.{u}) : ∀ scope : Scope.{u}, RawType → TypeForm scope.total → Type (u+2) where
  | universeType (scope : Scope.{u}) : Recipe host scope .typeUniverse .universeType
  | decoded {scope token code} (read : RawTerm.code host scope token = some code) :
    Recipe host scope (.decode token) (.decoded code)
  | identity {scope first next a b} (firstRead : RawTerm.code host scope first = some a)
      (nextRead : RawTerm.code host scope next = some b) :
    Recipe host scope (.codeIdentity first next) (.codeIdentity a b)
  | positive {scope token body code codomain} (read : RawTerm.code host scope token = some code)
      (tail : Recipe host (scope.decoded code) body codomain) :
    Recipe host scope (.positiveProduct token body) (.inductiveProduct code codomain)
  | external {scope token body domain codomain} (read : host.external.type scope.base token = some domain)
      (tail : Recipe host (scope.underExternal domain) body codomain) :
    Recipe host scope (.externalProduct token body) (.externalProduct (domain.reindex scope.parameters) codomain)

namespace Recipe

variable {written : RawType} {formation : TypeForm scope.total}

theorem derives (recipe : Recipe host scope written formation) : RawType.Derives host scope written formation := by
  induction recipe with
  | universeType scope => exact .typeUniverse scope
  | decoded read => exact .decode read
  | identity left right => exact .codeIdentity left right
  | positive read _ ih => exact .positiveProduct read ih
  | external read _ ih => exact .externalProduct read ih

theorem exists_of_derives (checked : RawType.Derives host scope written formation) : Nonempty (Recipe host scope written formation) := by
  induction checked with
  | typeUniverse scope => exact ⟨.universeType scope⟩
  | decode read => exact ⟨.decoded read⟩
  | codeIdentity left right => exact ⟨.identity left right⟩
  | positiveProduct read _ ih => obtain ⟨tail⟩ := ih; exact ⟨.positive read tail⟩
  | externalProduct read _ ih => obtain ⟨tail⟩ := ih; exact ⟨.external read tail⟩

noncomputable def ofDerives (checked : RawType.Derives host scope written formation) : Recipe host scope written formation :=
  Classical.choice (exists_of_derives checked)

theorem source_replay (recipe : Recipe host scope written formation) : RawType.elaborate host scope written = some formation :=
  (RawType.elaborate_iff (host := host)).mpr recipe.derives

theorem source_unique (first : Recipe host scope written formation)
    {nextFormation : TypeForm scope.total} (next : Recipe host scope written nextFormation) : HEq first next := by
  induction first with
  | universeType => cases next; rfl
  | decoded read =>
    cases next with
    | decoded found =>
      have equal := Option.some.inj (read.symm.trans found)
      cases equal
      rfl
  | identity left right =>
    cases next with
    | identity foundLeft foundRight =>
      have first := Option.some.inj (left.symm.trans foundLeft)
      have second := Option.some.inj (right.symm.trans foundRight)
      cases first
      cases second
      rfl
  | positive read tail ih =>
    cases next with
    | positive found next =>
      have same := Option.some.inj (read.symm.trans found)
      cases same
      have computed := Option.some.inj (tail.source_replay.symm.trans next.source_replay)
      cases computed
      obtain rfl := eq_of_heq (ih next)
      rfl
  | external read tail ih =>
    cases next with
    | external found next =>
      have same := Option.some.inj (read.symm.trans found)
      cases same
      have computed := Option.some.inj (tail.source_replay.symm.trans next.source_replay)
      cases computed
      obtain rfl := eq_of_heq (ih next)
      rfl

theorem ofDerives_replay (recipe : Recipe host scope written formation) (read : RawType.Derives host scope written formation) :
    ofDerives read = recipe :=
  eq_of_heq (source_unique _ _)

end Recipe

/-- Only non-product readings and extensions of the displayed lexical
    environment are supplied. Neither product takes a body predicate. -/
structure Rules (host : Host.{u}) where
  Env : (scope : Scope.{u}) → {P : Context.{u}} → Map P scope.total → Type (u+2)
  decoded : ∀ {scope : Scope.{u}} {token code} (_read : RawTerm.code host scope token = some code)
    {P Q : Context.{u}} {over : Map P scope.total}, Env scope over →
    ValueOver (.decoded code) over Q → Option (Formed Q)
  identity : ∀ {scope : Scope.{u}} {first next a b} (_firstRead : RawTerm.code host scope first = some a)
    (_nextRead : RawTerm.code host scope next = some b)
    {P Q : Context.{u}} {over : Map P scope.total}, Env scope over →
    ValueOver (.codeIdentity a b) over Q → Option (Formed Q)
  enterPositive : ∀ {scope : Scope.{u}} {token code} (_read : RawTerm.code host scope token = some code)
    {P Q : Context.{u}} {over : Map P scope.total}, Env scope over →
    (argument : ValueOver (.decoded code) over Q) → (predicate : Formed Q) →
    Env (scope.decoded code) (predicate.projection.thenMap argument.value)
  enterExternal : ∀ {scope : Scope.{u}} {token domain} (_read : host.external.type scope.base token = some domain)
    {P Q : Context.{u}} {over : Map P scope.total}, Env scope over →
    (prior : Map Q P) → (argument : Map Q (scope.underExternal domain).total) →
    argument.thenMap (SignatureKaposiKovacsDisplayedExternal.sourceDomain scope domain).family.projection = prior.thenMap over →
    Env (scope.underExternal domain) argument

namespace Rules

open SignatureKaposiKovacsDisplayedPositive (PositiveData ContextualData)
open SignatureKaposiKovacsDisplayedExternal (arguments retain largeEvaluation Evaluation)

variable (rules : Rules host)

/-- A universe field is the predicate fibration at its actual code,
    including when it occurs inside a nested product. -/
noncomputable def universePredicate (value : ValueOver .universeType over Q) : Formed Q :=
  .large (SignatureKaposiKovacsDisplayedRules.predicatesFor
    (value.value.thenMap (⟨fun point => point.2, fun _ _ => rfl⟩ :
      Map (TypeForm.universeType (Γ := scope.total)).formed.total russellUniverse.{u})))

noncomputable def ordinaryArgument {code : Term scope.total russellUniverse.{u}}
    {body : TypeForm (Russell.decodeFibrant code.name).family.total}
    (value : ValueOver (.inductiveProduct code body) over Q) :
    ValueOver (.decoded code) over (PositiveData.ordinary (Term.named value.value)).family.total :=
  ⟨(PositiveData.ordinary (Term.named value.value)).family.projection.thenMap value.prior,
    PositiveData.ordinaryValue (Term.named value.value),
    congrArg ((PositiveData.ordinary (Term.named value.value)).family.projection.thenMap) value.agrees⟩

private noncomputable def externalBody {domain : Fibrant.{u+1,u} scope.base}
    {body : TypeForm (scope.underExternal domain).total}
    (value : ValueOver (.externalProduct (domain.reindex scope.parameters) body) over Q)
    (predicate : Formed (Evaluation.BodySite (domain := domain) (value.prior.thenMap over) body.formed)) : Formed Q := by
  let current := largeEvaluation (domain := domain) (over := value.prior.thenMap over) body.formed value.value
    (fun point => congrArg (fun projection => projection.apply point) value.agrees)
  cases predicate with
  | small family => exact .large (current.displayProduct family)
  | large family => exact .large (current.displayProduct family)

/-- Follow the original formed type recursively. Each product enters
    the actual lifted context and computes its body there. -/
noncomputable def display : ∀ {scope : Scope.{u}} {written : RawType} {formation : TypeForm scope.total},
    Recipe host scope written formation → ∀ {P Q : Context.{u}} {over : Map P scope.total},
    rules.Env scope over → ValueOver formation over Q → Option (Formed Q)
  | _, _, _, .universeType _, _, _, _, _, value => some (universePredicate value)
  | _, _, _, .decoded read, _, _, _, environment, value => rules.decoded read environment value
  | _, _, _, .identity first next, _, _, _, environment, value => rules.identity first next environment value
  | scope, _, _, .positive (code := code) (codomain := codomain) read tail, _, _, _, environment, value =>
    let argument := ordinaryArgument value
    match rules.decoded read environment argument with
    | none => none
    | some predicate =>
      let extended := rules.enterPositive read environment argument predicate
      (display tail extended (genericValue (scope := scope.decoded code) codomain
        (predicate.projection.thenMap argument.value))).map
        fun result => .large ((⟨predicate, result⟩ : ContextualData (Term.named value.value)).displayed)
  | scope, _, _, .external (domain := domain) (codomain := codomain) read tail, _, _, over, environment, value =>
    let retained := retain scope domain (value.prior.thenMap over)
    let prior := (arguments scope domain (value.prior.thenMap over)).family.projection.thenMap value.prior
    let extended := rules.enterExternal read environment prior retained.value (Map.equal_of_apply_eq retained.over)
    (display tail extended (genericValue (scope := scope.underExternal domain) codomain retained.value)).map (externalBody value)

/-- The exact required atomic readings, in the generated argument
    contexts. The body evidence is itself another source reading. -/
noncomputable def Reads : ∀ {scope : Scope.{u}} {written : RawType} {formation : TypeForm scope.total},
    Recipe host scope written formation → ∀ {P Q : Context.{u}} {over : Map P scope.total},
    rules.Env scope over → ValueOver formation over Q → Formed Q → Prop
  | _, _, _, .universeType _, _, _, _, _, value, result => universePredicate value = result
  | _, _, _, .decoded read, _, _, _, environment, value, result => rules.decoded read environment value = some result
  | _, _, _, .identity first next, _, _, _, environment, value, result => rules.identity first next environment value = some result
  | scope, _, _, .positive (code := code) (codomain := codomain) read tail, _, _, _, environment, value, result =>
    let argument := ordinaryArgument value
    ∃ predicate, rules.decoded read environment argument = some predicate ∧
      ∃ bodyDisplay, Reads tail (rules.enterPositive read environment argument predicate)
        (genericValue (scope := scope.decoded code) codomain (predicate.projection.thenMap argument.value)) bodyDisplay ∧
      Formed.large ((⟨predicate, bodyDisplay⟩ : ContextualData (Term.named value.value)).displayed) = result
  | scope, _, _, .external (domain := domain) (codomain := codomain) read tail, _, _, over, environment, value, result =>
    let retained := retain scope domain (value.prior.thenMap over)
    let prior := (arguments scope domain (value.prior.thenMap over)).family.projection.thenMap value.prior
    ∃ bodyDisplay, Reads tail (rules.enterExternal read environment prior retained.value (Map.equal_of_apply_eq retained.over))
      (genericValue (scope := scope.underExternal domain) codomain retained.value) bodyDisplay ∧
      externalBody value bodyDisplay = result

theorem display_exact {written : RawType} {formation : TypeForm scope.total} (recipe : Recipe host scope written formation)
    (environment : rules.Env scope over) (value : ValueOver formation over Q) (result : Formed Q) :
    rules.display recipe environment value = some result ↔ rules.Reads recipe environment value result := by
  revert result value environment over P Q
  induction recipe with
  | universeType => intros; simp only [display, Reads, Option.some.injEq]
  | decoded => intros; rfl
  | identity => intros; rfl
  | positive read tail ih =>
    intro P Q over environment value result
    let argument := ordinaryArgument value
    have saved : ordinaryArgument value = argument := rfl
    cases selected : rules.decoded read environment argument with
    | none => simp [display, Reads, saved, selected]
    | some predicate =>
      simp only [display, Reads, saved, selected]
      constructor
      · intro found
        obtain ⟨body, accepted, same⟩ := Option.map_eq_some_iff.mp found
        exact ⟨predicate, rfl, body, (ih _ _ _).mp accepted, same⟩
      · rintro ⟨actual, known, body, accepted, same⟩
        have aligned := Option.some.inj known
        subst actual
        exact Option.map_eq_some_iff.mpr ⟨body, (ih _ _ _).mpr accepted, same⟩
  | external read tail ih =>
    intro P Q over environment value result
    rw [display, Reads, Option.map_eq_some_iff]
    exact ⟨fun ⟨body, found, same⟩ => ⟨body, (ih _ _ _).mp found, same⟩,
      fun ⟨body, found, same⟩ => ⟨body, (ih _ _ _).mpr found, same⟩⟩

/-- Supply the actual preceding displayed environments to the existing
    declaration generator. The checked derivation determines recursion. -/
noncomputable def declarationRule
    (environment : ∀ scope : Scope.{u}, ∀ {P : Context.{u}} (over : Map P scope.total), Option (rules.Env scope over)) :
    SignatureKaposiKovacsDisplayedTelescope.Rule host :=
  fun scope _ formation checked {_} over =>
    (environment scope over).bind fun active => rules.display (Recipe.ofDerives checked) active (fieldValue formation over)

theorem declaration_exact
    (environment : ∀ scope : Scope.{u}, ∀ {P : Context.{u}} (over : Map P scope.total), Option (rules.Env scope over))
    {written : RawType} {formation : TypeForm scope.total} (checked : RawType.Derives host scope written formation)
    (result : Formed (FieldContext formation over)) :
    rules.declarationRule environment scope written formation checked over = some result ↔
    ∃ active, environment scope over = some active ∧ rules.Reads (Recipe.ofDerives checked) active (fieldValue formation over) result := by
  rw [declarationRule, Option.bind_eq_some_iff]
  exact exists_congr fun active => and_congr Iff.rfl (display_exact rules _ _ _ _)

end Rules

end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedProductRecursion
