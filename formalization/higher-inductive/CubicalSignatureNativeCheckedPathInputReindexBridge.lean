import CubicalSignatureNativeCheckedPathInputBridge
import CubicalSignatureMemberConversionReplay

namespace NatCubical.Glue.Sections.SignatureNativeCheckedPathInputReindexBridge

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term MemberAt)
open SignatureLexicalTypeClosure (TypeForm Value)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsDecodedFields (Decoded Field)
open SignatureNativeCheckedPathInputSyntax (resultCode formation)
open SignatureNativeMemberPathTraceMaps (Realization beforePath pathCode)
open SignatureNativeCheckedPathInputApplication (implementation result callScope writtenCall)
open SignatureNativeBoundaryApplications (Section)
open SignatureLargeApplication (Over decodedArgument decodedArgument_at)
open SignatureLexicalChartReindex (BoundChart apply_named)
open SignatureMemberConversionReplay (ConversionReplay)

universe u

noncomputable section

variable {B P : Context.{u}} (clock : Map B (representable 1)) (source : Realization B) (change : Map P B)

private abbrev sample := source.binders.upper.lift
private abbrev shiftedSample := change.thenMap (sample source)

/-- The new operand is installed by the actual decoded field pullback. -/
def shiftedProof : Field (pathCode B) (shiftedSample source change) := source.path.pull change

def shiftedArgument : Value P := .core (.member _ (shiftedProof source change).member)

def shiftedFunction : Value P := (implementation clock).value (shiftedSample source change)

/-- The raw checker runs in a new total context with the transported external parameter. -/
def shiftedScope : Scope.{u} := ⟨B, P, change, [shiftedArgument source change, shiftedFunction clock source change]⟩

private def nativeCut {Γ A : Context.{u}} (code : Term A russellUniverse.{u})
    (body : TypeForm (Decoded code).total) (function : Section (.inductiveProduct code body))
    (parameter : Map Γ A) (field : Field code parameter) : Value Γ :=
  Value.applyAt parameter body (.named (parameter.thenMap function.name)) (fun point => function.over (parameter.apply point))
    (decodedArgument parameter code field.member) (decodedArgument_at parameter code field.member)

def shiftedResult : Value P :=
  nativeCut (pathCode B) (.decoded (resultCode B)) (implementation clock) (shiftedSample source change) (shiftedProof source change)

private theorem self_conversion (host : SignatureSurface.Host.{u}) {Γ : Context.{u}}
    (code : Map Γ russellUniverse.{u}) (member : MemberAt code) (admitted : host.converts code code) :
    host.member member = some member :=
  (host.member_eq_some member member).mpr ⟨admitted, by
    have sound : host.sound admitted = (rfl : code = code) := Subsingleton.elim _ _
    rw [sound]⟩

variable (oldHost newHost : Host.{u}) (conversions : ConversionReplay oldHost.identity newHost.identity)
  (admitted : oldHost.identity.converts ((sample source).thenMap (pathCode B).name) ((sample source).thenMap (pathCode B).name))

include conversions admitted in
private theorem checked_member : newHost.identity.member (shiftedProof source change).member = some (shiftedProof source change).member :=
  self_conversion newHost.identity ((shiftedSample source change).thenMap (pathCode B).name) (shiftedProof source change).member
    (conversions change rfl rfl admitted)

set_option maxHeartbeats 850000 in
include conversions admitted in
/-- The positive application itself is rechecked at the new scope and the new host conversion. -/
theorem rechecked : RawTerm.elaborate newHost (shiftedScope clock source change) writtenCall = some (shiftedResult clock source change) := by
  apply (RawTerm.positive_apply_iff newHost (shiftedScope clock source change) (.variable 1) (.variable 0) _).mpr
  refine ⟨shiftedFunction clock source change, shiftedArgument source change, rfl, rfl, ?_⟩
  exact (Value.positiveApply_product_iff newHost.identity (shiftedSample source change) (pathCode B) (.decoded (resultCode B))
    (.named ((shiftedSample source change).thenMap (implementation clock).name))
    (fun point => (implementation clock).over ((shiftedSample source change).apply point)) (shiftedArgument source change) _).mpr
      ⟨_, (shiftedProof source change).member, (shiftedProof source change).member, rfl,
        checked_member source change oldHost newHost conversions admitted, rfl⟩

private theorem pulled_argument {A : Context.{u}} (code : Term A russellUniverse.{u}) (parameter : Map B A)
    (value : Field code parameter) :
    (decodedArgument (change.thenMap parameter) code (Field.member (value.pull change))).name =
      change.thenMap (decodedArgument parameter code value.member).name :=
  (Field.member_reads (code := code) (parameter := change.thenMap parameter) (value.pull change)).trans
    (congrArg change.thenMap (Field.member_reads (code := code) (parameter := parameter) value).symm)

private theorem nativeCut_chart {A : Context.{u}} (code : Term A russellUniverse.{u})
    (body : TypeForm (Decoded code).total) (function : Section (.inductiveProduct code body))
    (parameter : Map B A) (field : Field code parameter) :
    BoundChart change (nativeCut code body function parameter field)
      (nativeCut code body function (change.thenMap parameter) (field.pull change)) := by
  let pulled : Field code (change.thenMap parameter) := field.pull change
  have arguments := pulled_argument change code parameter field
  have output := apply_named (domain := Russell.decodeFibrant code.name) change body.formed
    (.named (parameter.thenMap function.name))
    (.named ((change.thenMap parameter).thenMap function.name))
    (fun point => function.over (parameter.apply point))
    (fun point => function.over ((change.thenMap parameter).apply point))
    (decodedArgument parameter code field.member)
    (decodedArgument (change.thenMap parameter) code pulled.member)
    (decodedArgument_at parameter code field.member)
    (decodedArgument_at (change.thenMap parameter) code pulled.member) rfl arguments
  exact .same
    (oldAt := SignatureLargeApplication.apply_at parameter body.formed (.named (parameter.thenMap function.name))
      (fun point => function.over (parameter.apply point)) (decodedArgument parameter code field.member)
      (decodedArgument_at parameter code field.member))
    (nextAt := SignatureLargeApplication.apply_at (change.thenMap parameter) body.formed
      (.named ((change.thenMap parameter).thenMap function.name)) (fun point => function.over ((change.thenMap parameter).apply point))
      (decodedArgument (change.thenMap parameter) code pulled.member)
      (decodedArgument_at (change.thenMap parameter) code pulled.member)) arguments output

/-- Compare the interpreted results of the actual two cuts, including the complete decoded name. -/
theorem result_chart : BoundChart change (result clock source) (shiftedResult clock source change) :=
  nativeCut_chart change (pathCode B) (.decoded (resultCode B)) (implementation clock) (sample source) source.path

include conversions admitted in
theorem rechecked_with_chart :
    RawTerm.elaborate oldHost (callScope clock source) writtenCall = some (result clock source) ∧
    RawTerm.elaborate newHost (shiftedScope clock source change) writtenCall = some (shiftedResult clock source change) ∧
    BoundChart change (result clock source) (shiftedResult clock source change) :=
  ⟨SignatureNativeCheckedPathInputApplication.checked clock oldHost source admitted,
    rechecked clock source change oldHost newHost conversions admitted, result_chart clock source change⟩

end
end NatCubical.Glue.Sections.SignatureNativeCheckedPathInputReindexBridge
