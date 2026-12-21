import CubicalSignatureNativePrefixMemberJSource
import CubicalSignatureNativeAlgebraTelescope
import CubicalSignatureNativeCodedPathMotive

namespace NatCubical.Glue.Sections.SignatureNativeCheckedIdentityMotive

open BoundSides (CubeSub)
open SquareAxes
open SignatureIdentityCompiler (Context Binder MemberIdentity)
open SignatureSurface (MemberAt Synthesized SectionAt)
open SignatureSurface.Binding (MethodPremise motive_succeeds)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsDisplayedTermIdentity (BasedRead)
open SignatureNativePrefixMemberJSource (Elimination)
open SignatureNativeAlgebraTelescope (CheckedMemberIdentity)
open SignatureLexicalChartReindex (observeMember)
open SignatureBasedSourceReindex (universeRead)
open BasedIdentity.CodedPathMotive (encoding encodeDecoded encoding_precompose pathMotive filler_read eliminate_read)

universe u

noncomputable section

variable {host : Host.{u}} {scope : Scope.{u}} {binder : Binder scope.total}
  {domain lower upper rawMethod : RawTerm}
  (reading : BasedRead host scope binder (.memberIdentity domain lower upper) rawMethod)

/-- Invert the native motive read. The decoded domain and both endpoints
    are the actual values checked in the endpoint-and-proof scope. -/
def checked : CheckedMemberIdentity host (scope.underMotive binder) domain lower upper reading.code :=
  CheckedMemberIdentity.ofRead reading.codeAt

abbrev ambient := (checked reading).meaning.ambient
abbrev line := (checked reading).meaning.line

abbrev coded := reading.data.decoded

theorem code_exact :
    (coded reading).codes = StrictSmallDisplayedPaths.code (ambient reading) (line reading) :=
  reading.code_exact.trans (congrArg SignatureSurface.Term.name (checked reading).code_exact)

abbrev pathReading := encoding (ambient reading) (line reading) (coded reading) (code_exact reading)

abbrev reflexiveLine := (line reading).precompose binder.refl

abbrev reflexiveCode := StrictSmallDisplayedPaths.code (ambient reading) (reflexiveLine reading)

/-- The original method's code and member are retained before the
    successful conversion against the motive at reflexivity. -/
structure MethodRead (reading : BasedRead host scope binder (.memberIdentity domain lower upper) rawMethod) where
  name : Map scope.total russellUniverse.{u}
  member : MemberAt name
  source : reading.method = .member name member
  specialized : name = reflexiveCode reading

private theorem method_exists : Nonempty (MethodRead reading) := by
  have accepted : ∃ result, SignatureSurface.Binding.motive host.identity binder reading.code reading.method =
      some result := ⟨_, reading.prepared⟩
  have compatible := (motive_succeeds host.identity binder reading.code reading.method).mp accepted
  cases observed : reading.method with
  | code _ =>
    rw [observed] at compatible
    exact False.elim compatible
  | codePath _ _ =>
    rw [observed] at compatible
    exact False.elim compatible
  | member name member =>
    rw [observed] at compatible
    have original : name = binder.refl.thenMap reading.code.name := host.identity.sound compatible
    have expected := StrictSmallDisplayedPaths.precompose_code (ambient reading) (line reading) binder.refl
    exact ⟨⟨name, member, observed, original.trans
      ((congrArg binder.refl.thenMap (reading.code_exact.symm.trans (code_exact reading))).trans expected.symm)⟩⟩

def originalMethod : MethodRead reading := Classical.choice (method_exists reading)

namespace MethodRead

variable {reading} (method : MethodRead reading)

def memberAtReflexivity : MemberAt (reflexiveCode reading) := method.specialized ▸ method.member

private theorem observe_retag {first next : Map scope.total russellUniverse.{u}}
    (name : first = next) (member : MemberAt first) :
    observeMember (name ▸ member : MemberAt next) = observeMember member := by
  cases name
  rfl

theorem method_observation :
    observeMember method.memberAtReflexivity = (coded reading).method.thenMap (universeRead (coded reading).codes) :=
  (observe_retag method.specialized method.member).trans
    (SignatureNativePrefixMemberJSource.BasedRead.lexical_method_chart reading method.source)

/-- Name the method independently by first decoding the original
    supplied section at the reflexively specialized path type. -/
def nameInPath : Map scope.total (line reading).displayed.total :=
  method.memberAtReflexivity.term.name.thenMap ((encodeDecoded (ambient reading) (reflexiveLine reading)).value.thenMap
    (((line reading).precomposeMap binder.refl).value))

theorem nameInPath_at {d : Nat} (parameter : scope.total.At d) :
    (method.nameInPath.apply parameter).1 = binder.refl.apply parameter :=
  congrArg binder.refl.apply (((encodeDecoded (ambient reading) (reflexiveLine reading)).over
    (method.memberAtReflexivity.term.name.apply parameter)).trans (method.memberAtReflexivity.atParameter parameter))

theorem read_method :
    (coded reading).method.thenMap (pathReading reading).value = method.nameInPath := by
  apply Map.equal_of_apply_eq
  intro d parameter
  let original := method.memberAtReflexivity.term.name.apply parameter
  let prepared := (coded reading).method.apply parameter
  have parameterRead : prepared.1 = binder.refl.apply original.1 :=
    ((coded reading).overMethod parameter).trans (congrArg binder.refl.apply (method.memberAtReflexivity.atParameter parameter)).symm
  have atProbe := congrArg (fun map => map.apply parameter) method.method_observation
  have value := encoding_precompose (ambient reading) (line reading) (coded reading) (code_exact reading)
    binder.refl original prepared parameterRead atProbe.symm
  have atBase : ((pathReading reading).value.apply prepared).1 = (method.nameInPath.apply parameter).1 :=
    ((pathReading reading).over prepared).trans
      (((coded reading).overMethod parameter).trans (method.nameInPath_at parameter).symm)
  exact Sigma.ext atBase (PathLine.Member.heq_value atBase value)

end MethodRead

/-- Canonical path-family model of the actual checked source motive.
    Its two endpoint sections are the checked lower and upper members. -/
def canonical : BasedIdentity.Motive binder.pointed :=
  pathMotive (ambient reading) (line reading) (originalMethod reading).nameInPath (originalMethod reading).nameInPath_at

theorem filler_exact {d : Nat} (argument : binder.pointed.Based d) :
    (pathReading reading).value.apply ((coded reading).motive.filler argument) =
      (canonical reading).filler argument :=
  filler_read (ambient reading) (line reading) (coded reading) (code_exact reading)
    (originalMethod reading).nameInPath (originalMethod reading).nameInPath_at (originalMethod reading).read_method argument

theorem eliminate_exact {d : Nat} (argument : binder.pointed.Based d) :
    (pathReading reading).value.apply ((coded reading).motive.eliminate argument) =
      (canonical reading).eliminate argument :=
  eliminate_read (ambient reading) (line reading) (coded reading) (code_exact reading)
    (originalMethod reading).nameInPath (originalMethod reading).nameInPath_at (originalMethod reading).read_method argument

/-- Read the original whole J filler. Time is the newest coordinate,
    so the other coordinate always denotes the original identity axis. -/
def square {d : Nat} (argument : binder.pointed.Based d) : (ambient reading).family.total.At ((d+1)+1) :=
  (ambient reading).family.total.restrict
    ((pathReading reading).value.apply ((coded reading).motive.filler argument)).2.value (swapFresh d)

theorem square_canonical {d : Nat} (argument : binder.pointed.Based d) :
    square reading argument =
      (ambient reading).family.total.restrict ((canonical reading).filler argument).2.value (swapFresh d) :=
  congrArg (fun (value : (line reading).displayed.total.At (d+1)) =>
    (ambient reading).family.total.restrict value.2.value (swapFresh d)) (filler_exact reading argument)

theorem square_base {d : Nat} (argument : binder.pointed.Based d) :
    (ambient reading).family.projection.apply (square reading argument) =
      binder.scope.restrict ((line reading).line (binder.pointed.contraction argument)) (swapFresh d) := by
  let encoded := (pathReading reading).value.apply ((coded reading).motive.filler argument)
  have over : encoded.1 = binder.pointed.contraction argument :=
    ((pathReading reading).over ((coded reading).motive.filler argument)).trans ((coded reading).motive.filler_at argument)
  exact ((ambient reading).family.projection.natural encoded.2.value (swapFresh d)).symm.trans
    (congrArg (fun value => binder.scope.restrict value (swapFresh d))
      (encoded.2.atLine.trans (congrArg (line reading).line over)))

theorem square_bottom {d : Nat} (argument : binder.pointed.Based d) :
    (ambient reading).family.total.restrict (square reading argument) (CubeSub.close false) =
      ((originalMethod reading).nameInPath.apply argument.parameter).2.value := by
  rw [square_canonical, (ambient reading).family.total.compose, swap_close]
  exact congrArg (fun (member : (line reading).displayed.total.At d) => member.2.value)
    ((canonical reading).kan.cchmFilling.lower ((canonical reading).box argument) (Extent.empty_allowed d))

theorem square_top {d : Nat} (argument : binder.pointed.Based d) :
    (ambient reading).family.total.restrict (square reading argument) (CubeSub.close true) =
      ((pathReading reading).value.apply ((coded reading).motive.eliminate argument)).2.value := by
  rw [square_canonical, (ambient reading).family.total.compose, swap_close, eliminate_exact]
  exact congrArg (fun (member : (line reading).displayed.total.At d) => member.2.value)
    ((canonical reading).kan.cchmFilling.upper ((canonical reading).box argument) (Extent.empty_allowed d))

/-- Neither endpoint need be constant along the contraction. The two
    signed sides read the original lower and upper lexical terms. -/
theorem square_side {d : Nat} (argument : binder.pointed.Based d) (side : Bool) :
    (ambient reading).family.total.restrict (square reading argument) (closeJ d side) =
      (if side then (checked reading).upper.term.name else (checked reading).lower.term.name).apply
        (binder.pointed.contraction argument) := by
  unfold square
  rw [(ambient reading).family.total.compose]
  change (ambient reading).family.total.restrict _ ((swapFresh d).thenDo (CubeSub.close side).lift) = _
  rw [swap_close_lift]
  let encoded := (pathReading reading).value.apply ((coded reading).motive.filler argument)
  have over : encoded.1 = binder.pointed.contraction argument :=
    ((pathReading reading).over ((coded reading).motive.filler argument)).trans ((coded reading).motive.filler_at argument)
  exact (encoded.2.endpoint side).trans (congrArg ((line reading).endpoint side).apply over)

theorem square_natural {d e : Nat} (argument : binder.pointed.Based d) (sub : CubeSub d e) :
    (ambient reading).family.total.restrict (square reading argument) sub.lift.lift =
      square reading (binder.scope.restrict argument sub) := by
  rw [square_canonical, square_canonical, (ambient reading).family.total.compose, swap_lift_lift,
    ← (ambient reading).family.total.compose]
  exact congrArg (fun (member : (line reading).displayed.total.At (e+1)) =>
      (ambient reading).family.total.restrict member.2.value (swapFresh e))
    ((canonical reading).filler_natural argument sub)

section ActualElimination

variable {annotation point endpoint proof : RawTerm}
  (found : Elimination host scope annotation point (.memberIdentity domain lower upper) rawMethod endpoint proof)

/-- This is the whole evaluated square at the actual checked J
    substitution, including its original converted endpoint and proof. -/
def eliminationSquare {d : Nat} (parameter : scope.total.At d) :
    (ambient found.fixed.premises).family.total.At ((d+1)+1) :=
  square found.fixed.premises (found.fixed.result.arguments.identity.apply parameter)

theorem eliminationSquare_natural {d e : Nat} (parameter : scope.total.At d) (sub : CubeSub d e) :
    (ambient found.fixed.premises).family.total.restrict (eliminationSquare found parameter) sub.lift.lift =
      eliminationSquare found (scope.total.restrict parameter sub) :=
  (square_natural found.fixed.premises (found.fixed.result.arguments.identity.apply parameter) sub).trans
    (congrArg (square found.fixed.premises) (found.fixed.result.arguments.identity.natural parameter sub))


abbrev selectedArguments := found.fixed.result.arguments
abbrev resultLine := (line found.fixed.premises).precompose (selectedArguments found).identity
abbrev resultCode := StrictSmallDisplayedPaths.code (ambient found.fixed.premises) (resultLine found)

private abbrev nativeCode := found.fixed.premises.data.atArguments (selectedArguments found).identity

theorem result_code_exact : resultCode found = nativeCode found :=
  (StrictSmallDisplayedPaths.precompose_code (ambient found.fixed.premises) (line found.fixed.premises)
    (selectedArguments found).identity).trans
      (congrArg (selectedArguments found).identity.thenMap (code_exact found.fixed.premises).symm)

private def nativeResult : MemberAt (nativeCode found) :=
  cast (congrArg SectionAt (SignatureIdentityCompiler.Expr.result_type found.fixed.premises.data
    (selectedArguments found))) found.fixed.result.sectionAt

/-- The original kernel returns this member at the exact specialized
    motive code, before its harmless change to the compact path name. -/
theorem native_result_read :
    found.call.result.output = .member (nativeCode found) (nativeResult found) :=
  found.fixed.same.symm

/-- The ordinary emitted member retagged to the compact path at the
    actual original endpoint-and-proof substitution. -/
def resultAt : MemberAt (resultCode found) := (result_code_exact found).symm ▸ nativeResult found

theorem result_observation :
    observeMember (resultAt found) =
      (found.fixed.premises.data.elimination (selectedArguments found)).thenMap
        (universeRead (coded found.fixed.premises).codes) := by
  have original := found.result_observation
  rw [native_result_read, ← found.selected_arguments] at original
  exact (MethodRead.observe_retag (result_code_exact found).symm (nativeResult found)).trans (Option.some.inj original)

/-- The top face of the whole checked J square reads the complete
    emitted lexical member in the independently specialized motive. -/
theorem eliminationSquare_top {d : Nat} (parameter : scope.total.At d) :
    (ambient found.fixed.premises).family.total.restrict (eliminationSquare found parameter) (CubeSub.close true) =
      ((encodeDecoded (ambient found.fixed.premises) (resultLine found)).value.apply
        ((resultAt found).term.name.apply parameter)).2.value := by
  let premises := found.fixed.premises
  let change := (selectedArguments found).identity
  let provided := (resultAt found).term.name.apply parameter
  let selected := (coded premises).motive.eliminate (change.apply parameter)
  have bases : selected.1 = change.apply provided.1 :=
    ((coded premises).motive.eliminate_at (change.apply parameter)).trans
      (congrArg change.apply ((resultAt found).atParameter parameter)).symm
  have seen := congrArg (fun map => map.apply parameter) (result_observation found)
  exact (square_top premises (change.apply parameter)).trans
    (encoding_precompose (ambient premises) (line premises) (coded premises) (code_exact premises)
      change provided selected bases seen.symm)

end ActualElimination

end
end NatCubical.Glue.Sections.SignatureNativeCheckedIdentityMotive
