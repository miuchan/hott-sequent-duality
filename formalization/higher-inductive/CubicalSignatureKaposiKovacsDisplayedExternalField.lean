import CubicalSignatureKaposiKovacsDisplayedExternal
import CubicalSignatureKaposiKovacsDisplayedTelescope

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedExternal

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term)
open SignatureLargeFormations (Formed)
open SignatureLexicalTypeClosure (TypeForm TypeAt Value)
open SignatureKaposiKovacsSyntax
open SignatureKaposiKovacsBinding (Fields)
open SignatureKaposiKovacsDisplayedTelescope
open Evaluation (BodySite)

universe u

noncomputable section

variable {host : Host.{u}} (scope : Scope.{u}) (domain : Fibrant.{u+1,u} scope.base)
  (body : TypeForm (scope.underExternal domain).total) {Δ : Context.{u}} (over : Map Δ scope.total)

abbrev fieldType := TypeForm.externalProduct (sourceDomain scope domain) body

abbrev fieldParameter : Map (FieldContext (fieldType scope domain body) over) scope.total :=
  ((baseProjection (fieldType scope domain body)).pullbackProjection over).thenMap over

/-- Read the actual generic bound function in the checked field and
weaken it along the pullback of the displayed prefix. -/
def fieldFunction : Term (FieldContext (fieldType scope domain body) over)
    (Formed.product (sourceDomain scope domain) body.formed).total :=
  SignatureLargeApplication.weakenTerm
    ((baseProjection (fieldType scope domain body)).pullbackForget over)
    (Value.boundTerm (TypeAt.here (fieldType scope domain body)))

theorem field_function_at {d : Nat} (point : (FieldContext (fieldType scope domain body) over).At d) :
    (Formed.product (sourceDomain scope domain) body.formed).projection.apply
      ((fieldFunction scope domain body over).name.apply point) =
    (fieldParameter scope domain body over).apply point :=
  (Value.boundTerm_over (TypeAt.here (fieldType scope domain body)) point.val.2).trans point.property

def fieldEvaluation : Evaluation (domain := domain) (fieldParameter scope domain body over) body.formed :=
  largeEvaluation body.formed (fieldFunction scope domain body over).name (field_function_at scope domain body over)

/-- Use the actual body predicate at the generic field's evaluated
function, and construct its displayed product in the checked telescope. -/
def externalField
    (predicate : Fibrant.{u+1,u+1} (BodySite (domain := domain) (fieldParameter scope domain body over) body.formed)) :
    Formed (FieldContext (fieldType scope domain body) over) :=
  .large ((fieldEvaluation scope domain body over).displayProduct predicate)

abbrev ExternalProvider (host : Host.{u}) := ∀ (scope : Scope.{u}) (token : Nat) (writtenBody : RawType)
    (domain : Fibrant.{u+1,u} scope.base) (body : TypeForm (scope.underExternal domain).total),
    host.external.type scope.base token = some domain →
    RawType.Derives host (scope.underExternal domain) writtenBody body →
    ∀ {Δ : Context.{u}} (over : Map Δ scope.total),
      Option (Fibrant.{u+1,u+1} (BodySite (domain := domain) (fieldParameter scope domain body over) body.formed))

/-- The rule reads the external domain from the source zone and
recovers the actual checked body of that domain. The provider supplies
the body's display and the product rule computes the field's display. -/
def withExternal (provider : ExternalProvider host) (other : Rule host) : Rule host :=
  fun scope written formation checked {_} over =>
    match written with
    | .externalProduct token writtenBody =>
      match found : host.external.type scope.base token with
      | none => none
      | some domain =>
        match readBody : RawType.elaborate host (scope.underExternal domain) writtenBody with
        | none => none
        | some body =>
          have recovered : RawType.elaborate host scope (.externalProduct token writtenBody) =
              some (fieldType scope domain body) := by
            simp only [RawType.elaborate, found, readBody, fieldType, sourceDomain]
            rfl
          have same : fieldType scope domain body = formation :=
            Option.some.inj (recovered.symm.trans ((RawType.elaborate_iff (host := host)).mpr checked))
          same ▸ ((provider scope token writtenBody domain body found ((RawType.elaborate_iff (host := host)).mp readBody) over).map
            (externalField scope domain body over))
    | selected => other scope selected formation checked over

theorem external_exact (provider : ExternalProvider host) (other : Rule host)
    {token : Nat} {writtenBody : RawType} (found : host.external.type scope.base token = some domain)
    (checked : RawType.Derives host (scope.underExternal domain) writtenBody body) :
    withExternal provider other scope (.externalProduct token writtenBody) (fieldType scope domain body)
      (.externalProduct found checked) over =
      (provider scope token writtenBody domain body found checked over).map (externalField scope domain body over) := by
  simp only [withExternal]
  split
  · rename_i missing
    rw [found] at missing
    contradiction
  · rename_i resolved foundResolved
    have sameDomain := Option.some.inj (foundResolved.symm.trans found)
    subst resolved
    split
    · rename_i missing
      rw [(RawType.elaborate_iff (host := host)).mpr checked] at missing
      contradiction
    · rename_i resolved foundResolved
      have sameBody := Option.some.inj
        (foundResolved.symm.trans ((RawType.elaborate_iff (host := host)).mpr checked))
      subst resolved
      rfl

theorem generate_external (provider : ExternalProvider host) (other : Rule host)
    {token : Nat} {writtenBody : RawType} {rest : RawSignature}
    (found : host.external.type scope.base token = some domain)
    (checked : RawType.Derives host (scope.underExternal domain) writtenBody body)
    (fields : Fields host (scope.bind (fieldType scope domain body)) rest)
    (predicate : Fibrant.{u+1,u+1} (BodySite (domain := domain) (fieldParameter scope domain body over) body.formed))
    (given : provider scope token writtenBody domain body found checked over = some predicate)
    (tail : DisplayedFields fields (fieldErase (externalField scope domain body over predicate)))
    (continued : generate (withExternal provider other) fields (fieldErase (externalField scope domain body over predicate)) = some tail) :
    generate (withExternal provider other) (Fields.extend (fieldType scope domain body)
      (.externalProduct found checked) fields) over =
      some (.extend (externalField scope domain body over predicate) tail) := by
  simp only [generate, external_exact scope domain body over provider other found checked, given, Option.map_some, continued]

end

end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedExternal
