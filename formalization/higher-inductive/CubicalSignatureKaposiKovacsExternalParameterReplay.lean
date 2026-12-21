import CubicalSignatureKaposiKovacsScopedVariableReplay

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsExternalParameterReplay

open SignatureIdentityCompiler (Binder Context)
open SignatureSurface (Term)
open SignatureExternalProducts (Product Argument)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureLexicalTypeClosure (Value)
open SignatureKaposiKovacsScopedVariableReplay (Renaming code_iff_erase)
open SignatureBasedSourceReindex (binderOf forget_square)

universe u

noncomputable section

/-- Simultaneous substitution of actual external parameters and actual
    signature values. Both projections retain the same old external name. -/
structure ScopeChange (old next : Scope.{u}) where
  base : Map next.base old.base
  rename : Renaming old next
  parameters : next.parameters.thenMap base = rename.change.thenMap old.parameters

namespace ScopeChange

variable {old next : Scope.{u}} (change : ScopeChange old next)

/-- The native endpoint and proof binders retain the same external
    change, with their actual commuting forgetful map. -/
def underMotive (binder : Binder old.total) :
    ScopeChange (old.underMotive binder) (next.underMotive (binderOf change.rename.change binder)) where
  base := change.base
  rename := change.rename.underMotive binder
  parameters :=
    (congrArg (binderOf change.rename.change binder).forget.thenMap change.parameters).trans
      (congrArg (fun map => map.thenMap old.parameters) (forget_square change.rename.change binder)).symm

variable (original : Fibrant.{u+1,u} old.base)

abbrev nextExternal := original.reindex change.base

theorem domain_eq :
    (original.reindex old.parameters).reindex change.rename.change =
      (change.nextExternal original).reindex next.parameters :=
  (original.reindex_compose old.parameters change.rename.change).trans
    ((congrArg original.reindex change.parameters.symm).trans
      (original.reindex_compose change.base next.parameters).symm)

def totalComparison :
    FamilyMap ((change.nextExternal original).reindex next.parameters).family.projection
      (original.reindex old.parameters).family.projection change.rename.change :=
  (original.reindex old.parameters).family.realizedMap change.rename.change (congrArg Fibrant.family (change.domain_eq original))

def totalLift : (change.totalComparison original).Lift :=
  (original.reindex old.parameters).family.realizedLift change.rename.change
    (congrArg Fibrant.family (change.domain_eq original))

theorem parameters_afterExternal :
    (next.underExternal (change.nextExternal original)).parameters.thenMap
        (original.family.reindexFamilyMap change.base).value =
      (change.totalComparison original).value.thenMap (old.underExternal original).parameters := by
  apply Map.equal_of_apply_eq
  intro d point
  have first : change.base.apply (next.parameters.apply point.1) =
      old.parameters.apply ((change.totalComparison original).value.apply point).1 :=
    (congrArg (fun map => map.apply point.1) change.parameters).trans
      (congrArg old.parameters.apply ((change.totalComparison original).over point)).symm
  have fibre := (original.reindex old.parameters).family.realizedMap_value change.rename.change
    (congrArg Fibrant.family (change.domain_eq original)) point
  exact Sigma.ext first fibre.symm

/-- Opening a written external binder changes both the external base
    and the combined native scope by their actual Cartesian maps. -/
def underExternal : ScopeChange (old.underExternal original) (next.underExternal (change.nextExternal original)) where
  base := (original.family.reindexFamilyMap change.base).value
  rename := change.rename.underExternal original (change.nextExternal original) (change.totalComparison original)
  parameters := change.parameters_afterExternal original


section Arguments

open SignatureKaposiKovacsSyntax.ExternalTheory (pullArgument pulledArgument_over)

variable (argument : Argument original)

/-- Move the actual selected external argument along the external
    parameter change, before interpreting it in the combined scope. -/
def externalArgument : Argument (change.nextExternal original) :=
  pullArgument change.base argument

/-- The external argument pulled through the two zones reads the same
    whole original section as weakening the old interpreted argument. -/
theorem external_argument_named :
    (pullArgument next.parameters (change.externalArgument original argument)).term.name.thenMap
        (change.totalComparison original).value =
      change.rename.change.thenMap (pullArgument old.parameters argument).term.name := by
  let nextName := (pullArgument next.parameters (change.externalArgument original argument)).term.name
  let oldName := (pullArgument old.parameters argument).term.name
  let oldProjection := (original.family.reindexFamilyMap old.parameters).value
  have readOriginal : (nextName.thenMap (change.totalComparison original).value).thenMap oldProjection =
      (change.rename.change.thenMap oldName).thenMap oldProjection := by
    apply Map.equal_of_apply_eq
    intro d point
    have opening := congrArg (fun map => map.apply (nextName.apply point))
      (change.parameters_afterExternal original)
    have nextArgument := congrArg (fun map => map.apply point)
      (pulledArgument_over next.parameters (change.externalArgument original argument))
    have substituteArgument := congrArg (fun map => map.apply (next.parameters.apply point))
      (pulledArgument_over change.base argument)
    have changeParameter := congrArg (fun map => argument.term.name.apply (map.apply point)) change.parameters
    have oldArgument := congrArg (fun map => map.apply (change.rename.change.apply point))
      (pulledArgument_over old.parameters argument)
    exact opening.symm.trans
      ((congrArg (original.family.reindexFamilyMap change.base).value.apply nextArgument).trans
        (substituteArgument.trans (changeParameter.trans oldArgument.symm)))
  apply Map.equal_of_apply_eq
  intro d point
  apply (original.family.reindexLift old.parameters).ext
  · exact ((change.totalComparison original).over (nextName.apply point)).trans
      ((congrArg change.rename.change.apply ((pullArgument next.parameters (change.externalArgument original argument)).over point)).trans
        ((pullArgument old.parameters argument).over (change.rename.change.apply point)).symm)
  · exact congrArg (fun map => map.apply point) readOriginal

end Arguments

end ScopeChange

/-- Small external products with a finite written spine and an actual
    lexical code at the leaf. Their external arities need not be finite. -/
inductive ExternalCode : RawTerm → Type
  | var (slot : Nat) : ExternalCode (.variable slot)
  | product {written : RawTerm} (token : Nat) (body : ExternalCode written) :
      ExternalCode (.infinitaryProduct token written)

namespace ExternalCode

def rename (slots : Nat → Nat) : {written : RawTerm} → ExternalCode written → RawTerm
  | _, .var slot => .variable (slots slot)
  | _, .product token body => .infinitaryProduct token (rename slots body)

variable (source target : Host.{u})

/-- These obligations are restricted to the successive actual external
    reads of the written spine. Changing a base requires its displayed
    pullback only on the selected token. -/
def TokenReads : {old next : Scope.{u}} → ScopeChange old next → {written : RawTerm} → ExternalCode written → Prop
  | _, _, _, _, .var _ => True
  | old, next, change, _, .product token body =>
    ∀ {domain : Fibrant.{u+1,u} old.base}, source.external.type old.base token = some domain →
      target.external.type next.base token = some (change.nextExternal domain) ∧
        TokenReads (change.underExternal domain) body

private theorem product_code_along {A B : Context.{u}} (change : Map B A) (original : Product A) (next : Product B)
    (domain : original.domain.reindex change = next.domain)
    (names : next.body.name = (original.domain.family.realizedMap change
      (congrArg Fibrant.family domain)).value.thenMap original.body.name) :
    next.form.name = change.thenMap original.form.name := by
  rcases next with ⟨domain', body⟩
  change _ = domain' at domain
  subst domain'
  exact (congrArg (fun name => SmallDisplayedProducts.code (original.domain.reindex change)
    (Russell.decodeFibrant name)) names).trans (original.form_reindex change)

/-- Re-run the original native checker on every product and the actual
    leaf in the moved contexts, deriving strict code agreement. -/
theorem recheck {written : RawTerm} (shape : ExternalCode written) {old next : Scope.{u}}
    (change : ScopeChange old next) (tokens : TokenReads source target change shape)
    {original : Term old.total russellUniverse.{u}} (checked : RawTerm.code source old written = some original) :
    ∃ shifted, RawTerm.code target next (shape.rename change.rename.index) = some shifted ∧
      shifted.name = change.rename.change.thenMap original.name := by
  induction shape generalizing old next with
  | var slot => exact change.rename.codeVariable source target checked
  | product token body prior =>
    obtain ⟨value, raw, code⟩ := Option.bind_eq_some_iff.mp checked
    obtain ⟨domain, externalRead, oldBody, bodyAt, rfl⟩ := (RawTerm.infinitary_product_iff source old _ _ _).mp raw
    obtain ⟨newDomain, innerTokens⟩ := tokens externalRead
    obtain ⟨newBody, bodyRead, names⟩ := prior (change.underExternal domain) innerTokens bodyAt
    let oldProduct : Product old.total := ⟨domain.reindex old.parameters, oldBody⟩
    let newProduct : Product next.total := ⟨(change.nextExternal domain).reindex next.parameters, newBody⟩
    have originalForm : oldProduct.form = original := Option.some.inj code
    have reads := (RawTerm.infinitary_product_iff target next token _ (.core (.code newProduct.form))).mpr
      ⟨change.nextExternal domain, newDomain, newBody, bodyRead, rfl⟩
    exact ⟨newProduct.form, code_iff_erase.mpr (Option.bind_eq_some_iff.mpr ⟨_, reads, rfl⟩),
      (product_code_along change.rename.change oldProduct newProduct (change.domain_eq domain) names).trans
        (congrArg (fun term => change.rename.change.thenMap term.name) originalForm)⟩

end ExternalCode

end
end NatCubical.Glue.Sections.SignatureKaposiKovacsExternalParameterReplay
