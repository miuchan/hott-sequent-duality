import CubicalSignatureNativeCheckedPathInputRule
import CubicalSignatureNativeRootSections

namespace NatCubical.Glue.Sections.SignatureNativeCheckedPathInputApplication

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsDecodedFields (Decoded Field)
open SignatureNativeBoundaryApplications (Section)
open SignatureNativeCheckedPathInputSyntax (resultCode resultCode_name formation)
open SignatureNativeMemberPathTraceMaps (Realization beforePath pathCode pathDomain meaning)
open SignatureNativePathInputRule (evaluateCube evaluateCube_map evaluateCube_natural evaluateCube_constant)
open SignatureSurface (Term MemberAt)
open SignatureLexicalTypeClosure (Value)
open SignatureLargeApplication (decodedArgument decodedArgument_at)
open SignatureKaposiKovacsDeclarativeApplications (PositiveCut)

universe u

noncomputable section

variable {B : Context.{u}} (clock : Map B (representable 1))

private abbrev pathProjection (B : Context.{u}) := (Decoded (pathCode B)).projection

private def proofClock : Map (Decoded (pathCode B)).total (representable 1) :=
  (pathProjection B).thenMap ((beforePath B).parameters.thenMap clock)

/-- Read the full proof selected by the generic positive operand. -/
def proofLine {d : Nat} (point : (Decoded (pathCode B)).total.At d) : (Decoded (pathDomain B)).total.At (d+1) :=
  ((meaning B).proofDecode.apply point).2.value

theorem proofLine_natural {d e : Nat} (point : (Decoded (pathCode B)).total.At d) (sub : CubeSub d e) :
    (Decoded (pathDomain B)).total.restrict (proofLine point) sub.lift =
      proofLine ((Decoded (pathCode B)).total.restrict point sub) :=
  congrArg (fun cube : (meaning B).line.displayed.total.At e => cube.2.value)
    ((meaning B).proofDecode.natural point sub)

theorem proofLine_at {d : Nat} (point : (Decoded (pathCode B)).total.At d) :
    (Decoded (pathDomain B)).projection.apply (proofLine point) =
      (beforePath B).total.restrict ((pathProjection B).apply point) CubeSub.weaken :=
  ((meaning B).proofDecode.apply point).2.atLine.trans
    (congrArg (fun site => (beforePath B).total.restrict site CubeSub.weaken)
      ((meaning B).proof_decode_parameter point))

def evaluate : Map (Decoded (pathCode B)).total (Decoded (pathDomain B)).total where
  apply point := evaluateCube _ (proofLine point) ((proofClock clock).apply point)
  natural point sub := (evaluateCube_natural _ (proofLine point) ((proofClock clock).apply point) sub).trans
    ((congrArg (fun cube => evaluateCube _ cube ((representable 1).restrict ((proofClock clock).apply point) sub))
      (proofLine_natural point sub)).trans
        (congrArg (evaluateCube _ (proofLine ((Decoded (pathCode B)).total.restrict point sub)))
          ((proofClock clock).natural point sub)))

theorem evaluate_at {d : Nat} (point : (Decoded (pathCode B)).total.At d) :
    (Decoded (pathDomain B)).projection.apply ((evaluate clock).apply point) = (pathProjection B).apply point :=
  (evaluateCube_map (Decoded (pathDomain B)).projection (proofLine point) ((proofClock clock).apply point)).trans
    ((congrArg (fun line => evaluateCube _ line ((proofClock clock).apply point)) (proofLine_at point)).trans
      (evaluateCube_constant _ ((pathProjection B).apply point) ((proofClock clock).apply point)))

def resultMember : MemberAt (resultCode B).name :=
  (resultCode_name B).symm ▸ SignatureLexical.member (pathProjection B) (pathDomain B).name
    (evaluate clock) (evaluate_at clock)

/-- The implemented product evaluates the selected path, at the external clock, on every input. -/
def body : Section (.decoded (resultCode B)) := ⟨(resultMember clock).term.name, (resultMember clock).atParameter⟩

def implementation : Section (formation B) := (body clock).abstractPositive

variable (host : Host.{u}) (source : Realization B)

private abbrev sample := source.binders.upper.lift

def function : Value B := (implementation clock).value (sample source)

def argument : Value B := .core (.member _ source.path.member)

/-- The call scope contains the actual modeled implementation and accepted proof field. -/
def callScope : Scope.{u} := ⟨B, B, Map.identityMap B, [argument source, function clock source]⟩

def writtenCall : RawTerm := .positiveApply (.variable 1) (.variable 0)

def result : Value B := Value.applyAt (sample source) (.decoded (resultCode B))
  (.named ((sample source).thenMap (implementation clock).name))
  (fun point => (implementation clock).over ((sample source).apply point))
  (decodedArgument (sample source) (pathCode B) source.path.member)
  (decodedArgument_at (sample source) (pathCode B) source.path.member)

variable (converts : host.identity.converts ((sample source).thenMap (pathCode B).name)
  ((sample source).thenMap (pathCode B).name))

private theorem convert_self (identity : SignatureSurface.Host.{u}) {P : Context.{u}}
    (code : Map P russellUniverse.{u}) (member : MemberAt code) (compatible : identity.converts code code) :
    identity.member member = some member :=
  (identity.member_eq_some member member).mpr ⟨compatible, by
    have same : identity.sound compatible = (rfl : code = code) := Subsingleton.elim _ _
    rw [same]⟩

include converts in
private theorem argument_conversion : host.identity.member source.path.member = some source.path.member :=
  convert_self host.identity ((sample source).thenMap (pathCode B).name) source.path.member converts

include converts in
theorem accepted_cut : PositiveCut host.identity (function clock source) (argument source) (result clock source) := by
  apply PositiveCut.exact.mpr
  exact (Value.positiveApply_product_iff host.identity (sample source) (pathCode B) (.decoded (resultCode B))
    (.named ((sample source).thenMap (implementation clock).name))
    (fun point => (implementation clock).over ((sample source).apply point)) (argument source) _).mpr
    ⟨_, source.path.member, source.path.member, rfl, argument_conversion host source converts, rfl⟩

include converts in
theorem checked : RawTerm.elaborate host (callScope clock source) writtenCall = some (result clock source) :=
  (RawTerm.positive_apply_iff host (callScope clock source) (.variable 1) (.variable 0) (result clock source)).mpr
    ⟨function clock source, argument source, rfl, rfl, PositiveCut.exact.mp (accepted_cut clock host source converts)⟩

private theorem read_selected {A C : Context.{u}} (code : Term A russellUniverse.{u}) (change : Map C A)
    (field : Field code change) : (decodedArgument change code field.member).name = field.value :=
  Field.member_reads (code := code) (parameter := change) field

theorem selected_argument : (decodedArgument (sample source) (pathCode B) source.path.member).name = source.path.value :=
  read_selected (pathCode B) (sample source) source.path

include converts in
theorem result_reads : (body clock).At source.path.value (result clock source) := by
  obtain ⟨actual, raw, selected, inputRead, converted, answer⟩ :=
    Section.positive_cut host.identity (sample source) (body clock)
      ((implementation clock).value_at (sample source)) (accepted_cut clock host source converts)
  have same := SignatureSurface.Synthesized.member.inj (Option.some.inj inputRead)
  rcases same with ⟨rfl, equal⟩
  cases equal
  have accepted := argument_conversion host source converts
  have kept : selected = source.path.member := Option.some.inj (converted.symm.trans accepted)
  subst selected
  exact (selected_argument source) ▸ answer

end
end NatCubical.Glue.Sections.SignatureNativeCheckedPathInputApplication
