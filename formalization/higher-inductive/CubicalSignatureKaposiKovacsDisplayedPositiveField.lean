import CubicalSignatureKaposiKovacsDisplayedPositive

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedPositive

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term)
open SignatureLargeFormations (Formed)
open SignatureLexicalTypeClosure (TypeForm TypeAt Value)
open SignatureKaposiKovacsSyntax
open SignatureKaposiKovacsBinding (Fields)
open SignatureKaposiKovacsDisplayedTelescope

universe u

variable {host : Host.{u}} {scope : Scope.{u}} {Δ : Context.{u}} (over : Map Δ scope.total)
  (code : Term scope.total russellUniverse.{u})
  (body : TypeForm (Russell.decodeFibrant code.name).family.total)

/-- The underlying function at the original checked declaration is
    its actual generic local, read through the dependent field context. -/
noncomputable def fieldFunction :
    Term (FieldContext (TypeForm.inductiveProduct code body) over)
      (Formed.product (Russell.decodeFibrant code.name) body.formed).total :=
  SignatureLargeApplication.weakenTerm
    ((baseProjection (TypeForm.inductiveProduct code body)).pullbackForget over)
    (Value.boundTerm (TypeAt.here (TypeForm.inductiveProduct code body)))

theorem fieldFunction_at : PositiveData.parameter (fieldFunction over code body) =
    ((baseProjection (TypeForm.inductiveProduct code body)).pullbackProjection over).thenMap over := by
  apply Map.equal_of_apply_eq
  intro d point
  exact (Value.boundTerm_over (TypeAt.here (TypeForm.inductiveProduct code body)) point.val.2).trans point.property

/-- Form the displayed type at the same parameter and chosen underlying
    function used by the positive-product declaration. -/
noncomputable def positiveField (predicate : ContextualData (fieldFunction over code body)) :
    Formed (FieldContext (TypeForm.inductiveProduct code body) over) :=
  .large predicate.displayed

/-- A frontend supplies the domain and codomain displays for rule (3).
    The rule below forms their product, rather than asking for a
    preformed display of the output function space. -/
abbrev PositiveProvider (host : Host.{u}) := ∀ (scope : Scope.{u}) (written : RawType)
    (code : Term scope.total russellUniverse.{u}) (body : TypeForm (Russell.decodeFibrant code.name).family.total),
    RawType.Derives host scope written (.inductiveProduct code body) →
    ∀ {Δ : Context.{u}} (over : Map Δ scope.total), Option (ContextualData (fieldFunction over code body))

noncomputable def withPositive (provider : PositiveProvider host) (other : Rule host) : Rule host :=
  fun scope written formation =>
    match formation with
    | .inductiveProduct code body => fun read {_} over =>
      (provider scope written code body read over).map (positiveField over code body)
    | selected => fun read {_} over => other scope written selected read over

theorem positive_exact (provider : PositiveProvider host) (other : Rule host)
    {token : RawTerm} {writtenBody : RawType}
    (checked : RawType.Derives host scope (.positiveProduct token writtenBody) (.inductiveProduct code body)) :
    withPositive provider other scope (.positiveProduct token writtenBody) (.inductiveProduct code body) checked over =
      (provider scope (.positiveProduct token writtenBody) code body checked over).map (positiveField over code body) :=
  rfl

/-- On an original rule-(3) declaration the generator uses the nested
    display just constructed, and later declarations read its total. -/
theorem generate_positive (provider : PositiveProvider host) (other : Rule host)
    {token : RawTerm} {writtenBody : RawType} {rest : RawSignature}
    (checked : RawType.Derives host scope (.positiveProduct token writtenBody) (.inductiveProduct code body))
    (fields : Fields host (scope.bind (.inductiveProduct code body)) rest)
    (predicate : ContextualData (fieldFunction over code body))
    (found : provider scope (.positiveProduct token writtenBody) code body checked over = some predicate)
    (tail : DisplayedFields fields (fieldErase (positiveField over code body predicate)))
    (continued : generate (withPositive provider other) fields (fieldErase (positiveField over code body predicate)) = some tail) :
    generate (withPositive provider other) (Fields.extend (.inductiveProduct code body) checked fields) over =
      some (.extend (positiveField over code body predicate) tail) := by
  simp only [generate, positive_exact, found, Option.map_some, continued]

end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedPositive
