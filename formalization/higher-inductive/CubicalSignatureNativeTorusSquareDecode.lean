import CubicalSignatureNativeTorusActualMotive

namespace NatCubical.Glue.Sections.SignatureNativeTorusSquareDecode

open BoundSides (CubeSub)
open SquareAxes
open SignatureSurface (Term MemberAt)
open SignatureSurface.Binding (memberMeaning)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureLexicalTypeClosure (Value)
open SignatureIdentityCompiler (MemberIdentity)
open SignatureKaposiKovacsScopedVariableReplay (code_iff_erase)
open SignatureNativeTorusCompositeSource (PrefixRead Reflexive composite loopAnnotation squareCode atMember_of_core)
open SignatureNativeTorusActualMotive (CheckedComposition emitted_value)
open SignatureNativeTorusCheckedFillers (data loopsAt loop filler_result_concat)
open SignatureNativeTorusCells (BasedSquare Cell Loops Relation)

universe u

noncomputable section

variable {host : Host.{u}} {scope : Scope.{u}} (prefixRead : PrefixRead host scope)
  (first next : MemberAt prefixRead.loopCode)

abbrev identity : MemberIdentity scope.total := memberMeaning first next

private abbrev inner := prefixRead.loopIdentity.proofDecode
private abbrev ambient := prefixRead.loopIdentity.ambient.family.total
private abbrev projection := prefixRead.loopIdentity.ambient.family.projection

abbrev readLoop {d : Nat} (point : MemberAt prefixRead.loopCode) (parameter : scope.total.At d) :=
  ((inner prefixRead).apply (point.term.name.apply parameter)).2.value

abbrev WitnessCode := (Russell.decodeFibrant (identity prefixRead first next).code).family.total

section Cube

variable {d : Nat} (cube : (WitnessCode prefixRead first next).At d)
  {parameter : scope.total.At d} (atParameter : cube.1 = parameter)

private abbrev outer := (identity prefixRead first next).proofDecode.apply cube

include atParameter in
private theorem outer_parameter : (outer prefixRead first next cube).1 = parameter :=
  ((identity prefixRead first next).proof_decode_parameter cube).trans atParameter

private abbrev exterior := (outer prefixRead first next cube).2.value

include atParameter in
private theorem exterior_parameter :
    (exterior prefixRead first next cube).1 = scope.total.restrict parameter CubeSub.weaken :=
  (outer prefixRead first next cube).2.atLine.trans
    (congrArg (fun point => scope.total.restrict point CubeSub.weaken)
      (outer_parameter prefixRead first next cube atParameter))

include atParameter in
private theorem inner_parameter :
    ((inner prefixRead).apply (exterior prefixRead first next cube)).1 = scope.total.restrict parameter CubeSub.weaken :=
  (prefixRead.loopIdentity.proof_decode_parameter _).trans (exterior_parameter prefixRead first next cube atParameter)

private abbrev decoded := ((inner prefixRead).apply (exterior prefixRead first next cube)).2.value

def cubeValue : (ambient prefixRead).At ((d + 1) + 1) :=
  (ambient prefixRead).restrict (decoded prefixRead first next cube) (swapFresh d)

include atParameter in
private theorem square_base :
    (projection prefixRead).apply (cubeValue prefixRead first next cube) =
      scope.total.restrict parameter (dropBoth d) := by
  have original := ((inner prefixRead).apply (exterior prefixRead first next cube)).2.atLine
  have repeated := original.trans
    (congrArg (fun value => scope.total.restrict value CubeSub.weaken)
      (inner_parameter prefixRead first next cube atParameter))
  unfold cubeValue
  rw [← (projection prefixRead).natural, repeated, scope.total.compose, scope.total.compose]
  rfl

include atParameter in
private theorem square_end (side : Bool) :
    (ambient prefixRead).restrict (cubeValue prefixRead first next cube) (CubeSub.close side) =
      readLoop prefixRead (if side then next else first) parameter := by
  unfold cubeValue
  rw [(ambient prefixRead).compose, swap_close]
  let point := exterior prefixRead first next cube
  have restrictDecoded := congrArg (fun (decoded : prefixRead.loopIdentity.line.displayed.total.At d) => decoded.2.value)
    ((inner prefixRead).natural point (CubeSub.close side))
  have chosen := (outer prefixRead first next cube).2.endpoint side
  have reflex := outer_parameter prefixRead first next cube atParameter
  exact restrictDecoded.trans (congrArg (fun value => ((inner prefixRead).apply value).2.value)
    (chosen.trans (by
      cases side
      · exact congrArg first.term.name.apply reflex
      · exact congrArg next.term.name.apply reflex)))

include atParameter in
private theorem square_side (side : Bool) :
    (ambient prefixRead).restrict (cubeValue prefixRead first next cube) (closeJ d side) =
      (ambient prefixRead).restrict ((data prefixRead).point.apply parameter) CubeSub.weaken := by
  unfold cubeValue
  rw [(ambient prefixRead).compose]
  change (ambient prefixRead).restrict _ ((swapFresh d).thenDo (CubeSub.close side).lift) = _
  rw [swap_close_lift]
  have chosen := ((inner prefixRead).apply (exterior prefixRead first next cube)).2.endpoint side
  have atPoint : (prefixRead.loopIdentity.line.endpoint side).apply
      ((inner prefixRead).apply (exterior prefixRead first next cube)).1 =
        (data prefixRead).point.apply (scope.total.restrict parameter CubeSub.weaken) := by
    cases side <;> exact congrArg (data prefixRead).point.apply (inner_parameter prefixRead first next cube atParameter)
  exact chosen.trans (atPoint.trans ((data prefixRead).point.natural parameter CubeSub.weaken).symm)

include atParameter in
/-- Decode an arbitrary generalized proof cube at its given parameter. -/
def decodeCube :
    BasedSquare (data prefixRead).over parameter ((data prefixRead).point.apply parameter)
      (readLoop prefixRead first parameter) (readLoop prefixRead next parameter) where
  value := cubeValue prefixRead first next cube
  atBase := square_base prefixRead first next cube atParameter
  lower := square_end prefixRead first next cube atParameter false
  upper := square_end prefixRead first next cube atParameter true
  side := square_side prefixRead first next cube atParameter

theorem cubeValue_natural {e : Nat} (sub : CubeSub d e) :
    (ambient prefixRead).restrict (cubeValue prefixRead first next cube) sub.lift.lift =
      cubeValue prefixRead first next ((WitnessCode prefixRead first next).restrict cube sub) := by
  unfold cubeValue
  rw [(ambient prefixRead).compose, swap_lift_lift, ← (ambient prefixRead).compose]
  have original := congrArg (fun (value : (identity prefixRead first next).line.displayed.total.At e) => value.2.value)
    ((identity prefixRead first next).proofDecode.natural cube sub)
  have innerNatural := congrArg (fun (value : prefixRead.loopIdentity.line.displayed.total.At (e + 1)) => value.2.value)
    ((inner prefixRead).natural (exterior prefixRead first next cube) sub.lift)
  exact congrArg (fun value => (ambient prefixRead).restrict value (swapFresh e))
    (innerNatural.trans (congrArg (fun value => ((inner prefixRead).apply value).2.value) original))

end Cube

variable (square : MemberAt (identity prefixRead first next).code)

def squareValue {d : Nat} (parameter : scope.total.At d) : (ambient prefixRead).At ((d + 1) + 1) :=
  cubeValue prefixRead first next (square.term.name.apply parameter)

/-- Decode an actual term of the written higher identity to a complete
    square with the emitted composite loops as its two ends. -/
def decode {d : Nat} (parameter : scope.total.At d) :
    BasedSquare (data prefixRead).over parameter ((data prefixRead).point.apply parameter)
      (readLoop prefixRead first parameter) (readLoop prefixRead next parameter) :=
  decodeCube prefixRead first next (square.term.name.apply parameter) (square.atParameter parameter)

theorem decode_natural {d e : Nat} (parameter : scope.total.At d) (sub : CubeSub d e) :
    (ambient prefixRead).restrict (decode prefixRead first next square parameter).value sub.lift.lift =
      (decode prefixRead first next square (scope.total.restrict parameter sub)).value :=
  (cubeValue_natural prefixRead first next (square.term.name.apply parameter) sub).trans
    (congrArg (cubeValue prefixRead first next) (square.term.name.natural parameter sub))

variable (converts : Reflexive host)
  (lower : CheckedComposition prefixRead converts false) (upper : CheckedComposition prefixRead converts true)

private theorem composite_core (side : Bool) (read : CheckedComposition prefixRead converts side) :
    (RawTerm.elaborate host scope (composite side)).bind Value.eraseCore =
      some (.member prefixRead.loopCode read.output) := by
  have equation := (prefixRead.original converts side read.call).checks
  change RawTerm.elaborate host scope (composite side) = some (.core read.call.result.output) at equation
  rw [equation, read.returned]
  rfl

/-- The independent native check of the last raw type uses exactly the
    two originally selected lower and upper composite sections. -/
theorem code_reads :
    RawTerm.code host scope squareCode = some (Term.named (identity prefixRead lower.output upper.output).code) := by
  let printed := Term.named (identity prefixRead lower.output upper.output).code
  have native := (RawTerm.member_identity_iff host scope loopAnnotation
    (composite false) (composite true) (.core (.code printed))).mpr
    ⟨Term.named prefixRead.loopCode, prefixRead.loopAnnotation_reads converts, lower.output, upper.output,
      atMember_of_core converts (composite_core prefixRead converts false lower),
      atMember_of_core converts (composite_core prefixRead converts true upper), rfl⟩
  exact code_iff_erase.mpr (Option.bind_eq_some_iff.mpr ⟨_, native, rfl⟩)

/-- Read a term supplied at the independently computed terminal code.
    Determinism identifies that code with the displayed original endpoints. -/
def fromChecked {code : Term scope.total russellUniverse.{u}} (formed : RawTerm.code host scope squareCode = some code)
    (proof : MemberAt code.name) {d : Nat} (parameter : scope.total.At d) :
    BasedSquare (data prefixRead).over parameter ((data prefixRead).point.apply parameter)
      (readLoop prefixRead lower.output parameter) (readLoop prefixRead upper.output parameter) :=
  let same : code.name = (identity prefixRead lower.output upper.output).code :=
    congrArg Term.name (Option.some.inj (formed.symm.trans (code_reads prefixRead converts lower upper)))
  decode prefixRead lower.output upper.output (same ▸ proof) parameter

variable {code : Term scope.total russellUniverse.{u}} (formed : RawTerm.code host scope squareCode = some code)
  (proof : MemberAt code.name)

theorem fromChecked_natural {d e : Nat} (parameter : scope.total.At d) (sub : CubeSub d e) :
    (ambient prefixRead).restrict (fromChecked prefixRead converts lower upper formed proof parameter).value sub.lift.lift =
      (fromChecked prefixRead converts lower upper formed proof (scope.total.restrict parameter sub)).value :=
  decode_natural prefixRead lower.output upper.output _ parameter sub

private def selectedRelation {d : Nat} (parameter : scope.total.At d) :
    Relation (loopsAt prefixRead false parameter) (SignatureNativeTorusCheckedFillers.ambient prefixRead) :=
  let found := fromChecked prefixRead converts lower upper formed proof parameter
  ⟨found.value, found.atBase, found.lower.trans ((emitted_value prefixRead false converts lower.call lower.output
      lower.returned parameter).trans (filler_result_concat prefixRead false parameter)),
    found.upper.trans ((emitted_value prefixRead true converts upper.call upper.output
      upper.returned parameter).trans (filler_result_concat prefixRead true parameter)), found.side⟩

/-- An actual inhabitant of the terminal checked identity constructs
    the original four-faced cell, with its two original loop labels. -/
def cellFromChecked {d : Nat} (parameter : scope.total.At d) : Cell (loopsAt prefixRead false parameter) :=
  Relation.cell (SignatureNativeTorusCheckedFillers.ambient prefixRead)
    (selectedRelation prefixRead converts lower upper formed proof parameter)

theorem cellFromChecked_natural {d e : Nat} (parameter : scope.total.At d) (sub : CubeSub d e) :
    (ambient prefixRead).restrict (cellFromChecked prefixRead converts lower upper formed proof parameter).value sub.lift.lift =
      (cellFromChecked prefixRead converts lower upper formed proof (scope.total.restrict parameter sub)).value :=
  Relation.cell_pull_with (SignatureNativeTorusCheckedFillers.ambient prefixRead) sub
    (selectedRelation prefixRead converts lower upper formed proof parameter)
    (Loops.ext (first := (loopsAt prefixRead false parameter).pull sub)
      (next := loopsAt prefixRead false (scope.total.restrict parameter sub))
      ((data prefixRead).point.natural parameter sub) ((loop prefixRead false).natural parameter sub)
      ((loop prefixRead true).natural parameter sub))
    (selectedRelation prefixRead converts lower upper formed proof (scope.total.restrict parameter sub))
    (fromChecked_natural prefixRead converts lower upper formed proof parameter sub)

end
end NatCubical.Glue.Sections.SignatureNativeTorusSquareDecode
