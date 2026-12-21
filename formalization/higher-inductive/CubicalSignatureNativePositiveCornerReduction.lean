import CubicalSignatureSymbolicProjectionApplications
import CubicalSignatureNativeLexicalCechDescent
import CubicalSignatureNativePrefixCornerReplay

namespace NatCubical.Glue.Sections.SignatureNativePositiveCornerReduction

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureSurface (Term Synthesized MemberAt)
open SignatureLexicalTypeClosure (TypeForm Value)
open SignatureLargeApplication (Over weakenTerm)
open SignatureConstructorApplications (UnarySection)
open SignatureSymbolicProjectionApplications (positiveSection positiveSection_chart ErasesAt)
open SignatureLexicalChartReindex (MemberChart observeMember member_name_of_observe)
open SignatureNativeLexicalCechDescent (Checked)

universe u

noncomputable section

variable {host : Host.{u}} {scope : Scope.{u}} {X : Context.{u}}
  (parameter : Map scope.total X) (code : Term X russellUniverse.{u})

private abbrev canonical := positiveSection parameter code

/-- Compare the actual native function with the fixed projection section.
    Only the function name matters for execution of its positive cut. -/
structure ProjectionRead (fn : RawTerm) where
  function : Term scope.total (TypeForm.inductiveProduct code (canonical parameter code).body).formed.total
  over : Over (TypeForm.inductiveProduct code (canonical parameter code).body).formed.projection parameter function
  checked : RawTerm.elaborate host scope fn = some (.bound ⟨X, .inductiveProduct code (canonical parameter code).body, parameter⟩ function over)
  named : function.name = (canonical parameter code).function.name

variable {fn : RawTerm} (projection : ProjectionRead (host := host) parameter code fn)

private def actual : UnarySection scope.total where
  base := X
  parameter := parameter
  domain := code
  body := (canonical parameter code).body
  function := projection.function
  over := projection.over

private theorem apply_name {domain : Fibrant.{u+1,u} X} (body : Term domain.family.total russellUniverse.{u})
    (first next : Term scope.total (SignatureLargeFormations.Formed.product domain (TypeForm.decoded body).formed).total)
    (firstAt : Over (SignatureLargeFormations.Formed.product domain (TypeForm.decoded body).formed).projection parameter first)
    (nextAt : Over (SignatureLargeFormations.Formed.product domain (TypeForm.decoded body).formed).projection parameter next)
    (same : first.name = next.name) (argument : Term scope.total domain.family.total)
    (atArgument : Over domain.family.projection parameter argument) :
    Value.applyAt parameter (.decoded body) first firstAt argument atArgument = Value.applyAt parameter (.decoded body) next nextAt argument atArgument := by
  cases first
  cases next
  cases same
  rfl

/-- The genuine native positive cut reads the same decoded member as
    its independently written argument, including the full presheaf name. -/
def reduce (reflexive : host.identity.converts (parameter.thenMap code.name) (parameter.thenMap code.name))
    {arg : RawTerm} (argument : Checked host scope arg (parameter.thenMap code.name)) :
    {read : Checked host scope (.positiveApply fn arg) (parameter.thenMap code.name) //
      observeMember read.member = observeMember argument.member} := by
  let result := (actual parameter code projection).instantiate argument.member
  have squares : result = (canonical parameter code).instantiate argument.member :=
    apply_name parameter (Term.named ((Russell.decodeFibrant code.name).family.projection.thenMap code.name)) projection.function (canonical parameter code).function
      projection.over (canonical parameter code).over projection.named
      (SignatureLargeApplication.decodedArgument parameter code argument.member)
      (SignatureLargeApplication.decodedArgument_at parameter code argument.member)
  have known : ErasesAt result (parameter.thenMap code.name) (observeMember argument.member) :=
    squares.symm ▸ positiveSection_chart parameter code argument.member
  let chosen := Classical.choose known
  have exact := Classical.choose_spec known
  have converted : host.identity.member argument.member = some argument.member :=
    (host.identity.member_eq_some _ _).mpr ⟨reflexive, rfl⟩
  have applied := (UnarySection.applies (actual parameter code projection) host.identity argument.value result).mpr
    ⟨_, argument.member, argument.member, argument.erased, converted, rfl⟩
  exact ⟨⟨result, (RawTerm.positive_apply_iff host scope fn arg result).mpr
    ⟨_, argument.value, projection.checked, argument.checked, applied⟩, chosen, exact.1⟩, exact.2⟩

/-- Naming equality of the result follows from the entire observation,
    even though the returned lexical syntax can contain a native cut. -/
theorem reduced_term_name (reflexive : host.identity.converts (parameter.thenMap code.name) (parameter.thenMap code.name))
    {arg : RawTerm} (argument : Checked host scope arg (parameter.thenMap code.name)) :
    (reduce parameter code projection reflexive argument).val.member.term.name = argument.member.term.name :=
  member_name_of_observe _ _ (reduce parameter code projection reflexive argument).property

end
end NatCubical.Glue.Sections.SignatureNativePositiveCornerReduction
