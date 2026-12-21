import CubicalSignatureNativeTelescopeTransport
import CubicalSignatureDecodedFieldCubes
import CubicalSignatureNativeFieldCubes

namespace NatCubical.Glue.Sections.SignatureNativeCoherentProduct

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureSurface (Term)
open SignatureLexicalTypeClosure (TypeForm)
open SignatureLargeFormations (Formed)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsTerminalSpines (Cursor PositiveInput)
open SignatureKaposiKovacsLargeGuardedFields (Graph)
open SignatureKaposiKovacsDecodedFields (Decoded Field)
open SignatureNativeAlgebraMaps (UniverseField)
open SignatureAlgebraMapCubes (At Parameters)
open SignatureDecodedFieldCubes (keepTime)
open SignatureNativeTelescopeTransport (ArgumentOver cut cut_weaken)
open SignatureLargeApplication (weakenTerm)

universe u

noncomputable section

variable {A X Ω : Context.{u}}

def domainAt (domain : Term A russellUniverse.{u}) (parameter : Map X A) : UniverseField.{u} :=
  ⟨X, parameter.thenMap domain.name⟩

abbrev Total (field : UniverseField.{u}) := field.family.family.total

def nativeArgument (domain : Term A russellUniverse.{u}) (parameter : Map X A) :
    FamilyMap (domainAt domain parameter).over (Decoded domain).projection parameter :=
  SignatureLexical.decodedMap parameter domain.name

section NamedCut

variable {domain : Fibrant.{u+1,u} A} (body : Formed domain.family.total)
  {before after : Map Ω A}
  {first : ArgumentOver (Formed.product domain body).projection before}
  {next : ArgumentOver (Formed.product domain body).projection after}
  {oldArg : ArgumentOver domain.family.projection before}
  {newArg : ArgumentOver domain.family.projection after}

private theorem cut_names (sameFunction : first.term.name = next.term.name) (sameInput : oldArg.term.name = newArg.term.name) :
    (cut body first oldArg).term.name = (cut body next newArg).term.name := by
  apply Map.equal_of_apply_eq
  intro degree point
  have functionName := congrArg (fun map => map.apply point) sameFunction
  have argumentName := congrArg (fun map => map.apply point) sameInput
  cases body <;>
    exact DependentProduct.evaluate_eq functionName argumentName
      ((oldArg.over point).trans (first.over point).symm) ((newArg.over point).trans (next.over point).symm)

end NamedCut

section Open

variable {domain : Term A russellUniverse.{u}} {body : Term (Decoded domain).total russellUniverse.{u}}
  {parameter : Map X A} (function : Graph (.inductiveProduct domain (.decoded body)) parameter)

set_option hygiene false in
local notation "Dom" => domainAt domain parameter
set_option hygiene false in
local notation "Read" => nativeArgument domain parameter

private def functionTerm : ArgumentOver (TypeForm.inductiveProduct domain (.decoded body)).formed.projection parameter :=
  ⟨.named function.value, fun point => congrArg (fun map => map.apply point) function.over⟩

private def openingArgument : ArgumentOver (Decoded domain).projection ((Dom).over.thenMap parameter) :=
  ⟨.named (Read).value, (Read).over⟩

/-- The actual binder argument opens the native function by its original
dependent cut. Its result lies over the full original decoded domain. -/
def opening : Field body (Read).value :=
  let named := cut (TypeForm.decoded body).formed ((functionTerm function).weaken (Dom).over) (openingArgument (domain := domain))
  ⟨named.term.name, Map.equal_of_apply_eq named.over⟩

def bodyAt (domain : Term A russellUniverse.{u}) (body : Term (Decoded domain).total russellUniverse.{u})
    (parameter : Map X A) : UniverseField.{u} :=
  ⟨Total (domainAt domain parameter), (nativeArgument domain parameter).value.thenMap body.name⟩

/-- Regard the cut as a section of the actual dependent result code
after pulling it to this model's sampled arguments. -/
def opened : Field (weakenTerm (Read).value body) (Map.identityMap (Total (Dom))) :=
  (opening function).pullBase (Read).value (Map.identityMap (Total (Dom)))

theorem opened_reads :
    (opened function).value.thenMap ((⟨(Decoded domain).total, body.name⟩ : UniverseField.{u}).projection (Read).value).value =
      (opening function).value :=
  (opening function).pullBase_reads (Read).value (Map.identityMap (Total (Dom)))

/-- The same chosen function evaluated at an arbitrary name in its
sampled domain, via the native cut. -/
def atArgument (argument : Map Ω (Total (Dom))) :
    Field body (argument.thenMap (Read).value) :=
  let native : ArgumentOver (Decoded domain).projection ((argument.thenMap (Dom).over).thenMap parameter) :=
    ⟨.named (argument.thenMap (Read).value), fun point => (Read).over (argument.apply point)⟩
  let result := cut (TypeForm.decoded body).formed ((functionTerm function).weaken (argument.thenMap (Dom).over)) native
  ⟨result.term.name, Map.equal_of_apply_eq result.over⟩

theorem atArgument_opening (argument : Map Ω (Total (Dom))) :
    (atArgument function argument).value = argument.thenMap (opening function).value := by
  let fn := (functionTerm function).weaken (Dom).over
  let arg := openingArgument (domain := domain) (parameter := parameter)
  exact (cut_names (TypeForm.decoded body).formed (first := (functionTerm function).weaken (argument.thenMap (Dom).over))
    (next := fn.weaken argument) rfl rfl).trans (cut_weaken (TypeForm.decoded body).formed fn arg argument)

end Open

section ActualCut

variable {host : Host.{u}} {current : Scope.{u}} {head argument : RawTerm}
  {domain : Term A russellUniverse.{u}} {body : Term (Decoded domain).total russellUniverse.{u}}
  {cursor : Cursor host current (.inductiveProduct domain (.decoded body)) head}
  (input : PositiveInput cursor argument)

def originalGraph (cursor : Cursor host current (.inductiveProduct domain (.decoded body)) head) : Graph (.inductiveProduct domain (.decoded body)) cursor.sectionValue.parameter :=
  Graph.ofSection cursor.sectionValue

theorem positiveCut_name :
    input.result.term.name = (atArgument (originalGraph cursor) input.checked.term.name).value := by
  let firstFn : ArgumentOver (TypeForm.inductiveProduct domain (.decoded body)).formed.projection cursor.sectionValue.parameter :=
    ⟨cursor.sectionValue.term, cursor.sectionValue.over⟩
  let firstArg : ArgumentOver (Decoded domain).projection cursor.sectionValue.parameter :=
    ⟨input.argumentAt, input.argumentAt_over⟩
  apply cut_names (TypeForm.decoded body).formed (first := firstFn) (oldArg := firstArg)
  · apply Map.equal_of_apply_eq
    intro degree point
    exact congrArg cursor.sectionValue.term.name.apply (input.checked.atParameter point).symm
  · rfl

/-- Invert the native positive cut and identify its complete result
name with the normalized open application at its independently checked argument. -/
theorem positiveCut_exact :
    RawTerm.elaborate host current (.positiveApply head argument) = some input.result.value ∧
      input.result.term.name = input.checked.term.name.thenMap (opening (originalGraph cursor)).value :=
  ⟨input.next.read, (positiveCut_name input).trans (atArgument_opening (originalGraph cursor) input.checked.term.name)⟩

theorem positiveCut_projection :
    (input.checked.term.name.thenMap (opened (originalGraph cursor)).value).thenMap
      (SignatureLexical.decodedMap (nativeArgument domain cursor.sectionValue.parameter).value body.name).value =
    input.result.term.name :=
  (congrArg input.checked.term.name.thenMap (opened_reads (originalGraph cursor))).trans
    (positiveCut_exact input).2.symm

end ActualCut

/-- Name a binder argument and an arbitrary generalized exterior cube
in the same probe. -/
def probe {D : Context.{u}} {rank : Nat} (argument : Map Ω D) (time : Map Ω (representable rank)) :
    Map Ω (Parameters D rank) where
  apply point := (argument.apply point, time.apply point)
  natural point sub := Prod.ext (argument.natural point sub) (time.natural point sub)

private theorem equal_pulled_maps {D : Context.{u}} (target : UniverseField.{u}) (chart : Map D target.base)
    {left right : Map Ω (Total (target.pull chart))}
    (parameters : left.thenMap (target.pull chart).over = right.thenMap (target.pull chart).over)
    (projected : left.thenMap (target.projection chart).value = right.thenMap (target.projection chart).value) :
    left = right := by
  apply Map.equal_of_apply_eq
  intro d point
  exact target.pull_compare chart (congrArg (fun name => name.apply point) parameters)
    (congrArg (fun name => name.apply point) projected)

section Comparison

variable {B Y : Context.{u}}
  {sourceDomain : Term A russellUniverse.{u}} {targetDomain : Term B russellUniverse.{u}}
  {sourceBody : Term (Decoded sourceDomain).total russellUniverse.{u}}
  {targetBody : Term (Decoded targetDomain).total russellUniverse.{u}}
  {parameter : Map X A} {targetParameter : Map Y B} {change : Map X Y} {rank : Nat}

set_option hygiene false in
local notation "SourceArg" => domainAt sourceDomain parameter
set_option hygiene false in
local notation "TargetArg" => domainAt targetDomain targetParameter
set_option hygiene false in
local notation "SourceBody" => bodyAt sourceDomain sourceBody parameter
set_option hygiene false in
local notation "TargetBody" => bodyAt targetDomain targetBody targetParameter

variable (arguments : At (source := SourceArg) (target := TargetArg) change rank)

/-- The codomain map lies over the actual image of the whole binder
argument cube, so its target family can depend on the argument. -/
abbrev DependentMap :=
  FamilyMap (keepTime (SourceBody).over rank) (TargetBody).over arguments.value

def transportedArgument (argument : Map Ω (Total (SourceArg))) (time : Map Ω (representable rank)) :
    Map Ω (Total (TargetArg)) :=
  (probe argument time).thenMap arguments.value

variable (bodyMap : DependentMap (sourceBody := sourceBody) (targetBody := targetBody) arguments)
  (source : Graph (.inductiveProduct sourceDomain (.decoded sourceBody)) parameter)
  (target : Graph (.inductiveProduct targetDomain (.decoded targetBody)) targetParameter)

/-- The chosen native functions agree pointwise on the transported
dependent arguments, including every exterior cube. -/
def Preserves : Prop :=
  (keepTime (opened source).value rank).thenMap bodyMap.value = arguments.value.thenMap (opened target).value

theorem preserves_probe (preserves : Preserves arguments bodyMap source target)
    (argument : Map Ω (Total (SourceArg))) (time : Map Ω (representable rank)) :
    (probe (argument.thenMap (opened source).value) time).thenMap bodyMap.value =
      (transportedArgument arguments argument time).thenMap (opened target).value :=
  congrArg (probe argument time).thenMap preserves

/-- Reindex the dependent comparison by restricting the exterior cube. -/
def restrictBody {degree : Nat} (sub : CubeSub rank degree) :
    DependentMap (sourceBody := sourceBody) (targetBody := targetBody) (SignatureAlgebraMapCubes.restrict arguments sub) :=
  ⟨(SignatureAlgebraMapCubes.time (Total (SourceBody)) sub).thenMap bodyMap.value,
    fun point => bodyMap.over ((SignatureAlgebraMapCubes.time (Total (SourceBody)) sub).apply point)⟩

theorem preserves_restrict {degree : Nat} (sub : CubeSub rank degree)
    (preserves : Preserves arguments bodyMap source target) :
    Preserves (SignatureAlgebraMapCubes.restrict arguments sub) (restrictBody arguments bodyMap sub) source target :=
  congrArg (SignatureAlgebraMapCubes.time (Total (SourceArg)) sub).thenMap preserves

section TargetChart

variable {D : Context.{u}} (chart : Map D (Total (TargetArg)))
  (argumentName : Map (Parameters (Total (SourceArg)) rank) D)
  (realizes : argumentName.thenMap chart = arguments.value)

private def rebaseBody :
    FamilyMap (keepTime (SourceBody).over rank) (TargetBody).over (argumentName.thenMap chart) :=
  ⟨bodyMap.value, fun point => (bodyMap.over point).trans
    (congrArg (fun map => map.apply ((keepTime (SourceBody).over rank).apply point)) realizes.symm)⟩

/-- Factor the dependent comparison through any chosen target chart of
the transported argument, by the actual Russell pullback. -/
def factorBody : FamilyMap (keepTime (SourceBody).over rank) ((TargetBody).pull chart).over argumentName :=
  UniverseField.factorFamily (target := TargetBody) chart argumentName (rebaseBody arguments bodyMap chart argumentName realizes)

theorem factorBody_projects :
    (factorBody arguments bodyMap chart argumentName realizes).value.thenMap ((TargetBody).projection chart).value =
      bodyMap.value :=
  congrArg FamilyMap.value (UniverseField.factorFamily_projection (target := TargetBody) chart argumentName
    (rebaseBody arguments bodyMap chart argumentName realizes))

theorem factorBody_at {degree : Nat} (point : (Parameters (Total (SourceBody)) rank).At degree) :
    ((TargetBody).projection chart).value.apply ((factorBody arguments bodyMap chart argumentName realizes).value.apply point) =
      bodyMap.value.apply point :=
  (SignatureLexical.decodedLift chart (TargetBody).code).lift_value _ _ _

def openedAtChart : Field (weakenTerm chart (weakenTerm (nativeArgument targetDomain targetParameter).value targetBody)) (Map.identityMap D) :=
  let pulledPoint : Field (weakenTerm (nativeArgument targetDomain targetParameter).value targetBody) chart := (opened target).pull chart
  Field.pullBase chart (Map.identityMap D) pulledPoint

theorem openedAtChart_reads :
    (openedAtChart target chart).value.thenMap ((TargetBody).projection chart).value =
      chart.thenMap (opened target).value :=
  let pulledPoint : Field (weakenTerm (nativeArgument targetDomain targetParameter).value targetBody) chart := (opened target).pull chart
  Field.pullBase_reads chart (Map.identityMap D) pulledPoint

theorem openedAtChart_at {degree : Nat} (point : D.At degree) :
    ((TargetBody).projection chart).value.apply ((openedAtChart target chart).value.apply point) =
      (opened target).value.apply (chart.apply point) :=
  (SignatureLexical.decodedLift chart (TargetBody).code).lift_value _ _ _

set_option maxHeartbeats 800000 in
theorem preserves_factor (preserves : Preserves arguments bodyMap source target) :
    (keepTime (opened source).value rank).thenMap (factorBody arguments bodyMap chart argumentName realizes).value =
      argumentName.thenMap (openedAtChart target chart).value := by
  apply equal_pulled_maps (TargetBody) chart
  · apply Map.equal_of_apply_eq
    intro degree point
    have sourceBase : (keepTime (SourceBody).over rank).apply ((keepTime (opened source).value rank).apply point) = point :=
      Prod.ext ((opened source).atParameter point.1) rfl
    exact (((factorBody arguments bodyMap chart argumentName realizes).over
      ((keepTime (opened source).value rank).apply point)).trans (congrArg argumentName.apply sourceBase)).trans
        ((openedAtChart target chart).atParameter (argumentName.apply point)).symm
  · let original : Map (Parameters (Total (SourceArg)) rank) (Parameters (Total (SourceBody)) rank) :=
      keepTime (opened source).value rank
    let targetOutput : Map (Total (TargetArg)) (Total (TargetBody)) := (opened target).value
    have firstName := congrArg original.thenMap (factorBody_projects arguments bodyMap chart argumentName realizes)
    have lastName := congrArg argumentName.thenMap (openedAtChart_reads target chart)
    have same := congrArg (fun input : Map (Parameters (Total (SourceArg)) rank) (Total (TargetArg)) => input.thenMap targetOutput) realizes.symm
    exact firstName.trans (preserves.trans (same.trans lastName.symm))

end TargetChart

end Comparison

section NativeComparison

variable {B : Context.{u}} {leftHost rightHost : Host.{u}} {leftScope rightScope : Scope.{u}}
  {leftHead rightHead leftWord rightWord : RawTerm}
  {leftDomain : Term A russellUniverse.{u}} {rightDomain : Term B russellUniverse.{u}}
  {leftBody : Term (Decoded leftDomain).total russellUniverse.{u}}
  {rightBody : Term (Decoded rightDomain).total russellUniverse.{u}}
  {leftCursor : Cursor leftHost leftScope (.inductiveProduct leftDomain (.decoded leftBody)) leftHead}
  {rightCursor : Cursor rightHost rightScope (.inductiveProduct rightDomain (.decoded rightBody)) rightHead}
  {change : Map leftScope.total rightScope.total} {rank : Nat}
  (arguments : At (source := domainAt leftDomain leftCursor.sectionValue.parameter)
    (target := domainAt rightDomain rightCursor.sectionValue.parameter) change rank)
  (bodyMap : DependentMap (sourceBody := leftBody) (targetBody := rightBody) arguments)
  (leftInput : PositiveInput leftCursor leftWord) (rightInput : PositiveInput rightCursor rightWord)
  (time : Map leftScope.total (representable rank))

/-- Link the pointwise law to the two original positive cuts. When the
image of the selected argument is the target's checked argument, the
two actual sampled outputs are the values being compared. -/
theorem positivePair_preserves
    (law : Preserves arguments bodyMap (originalGraph leftCursor) (originalGraph rightCursor))
    (sameArgument : transportedArgument arguments leftInput.checked.term.name time =
      change.thenMap rightInput.checked.term.name) :
    let leftValue := leftInput.checked.term.name.thenMap (opened (originalGraph leftCursor)).value
    let rightValue := rightInput.checked.term.name.thenMap (opened (originalGraph rightCursor)).value
    (probe leftValue time).thenMap bodyMap.value = change.thenMap rightValue ∧
      leftValue.thenMap (SignatureLexical.decodedMap (nativeArgument leftDomain leftCursor.sectionValue.parameter).value leftBody.name).value =
        leftInput.result.term.name ∧
      rightValue.thenMap (SignatureLexical.decodedMap (nativeArgument rightDomain rightCursor.sectionValue.parameter).value rightBody.name).value =
        rightInput.result.term.name ∧
      RawTerm.elaborate leftHost leftScope (.positiveApply leftHead leftWord) = some leftInput.result.value ∧
      RawTerm.elaborate rightHost rightScope (.positiveApply rightHead rightWord) = some rightInput.result.value := by
  refine ⟨?_, ?_, ?_, (positiveCut_exact leftInput).1, (positiveCut_exact rightInput).1⟩
  · exact (preserves_probe arguments bodyMap (originalGraph leftCursor) (originalGraph rightCursor)
      law leftInput.checked.term.name time).trans
        (congrArg (fun map => map.thenMap (opened (originalGraph rightCursor)).value) sameArgument)
  · exact positiveCut_projection leftInput
  · exact positiveCut_projection rightInput

end NativeComparison

section Anchored

open SignatureNativeFieldAnchors (Anchor)

variable {B Y : Context.{u}} {leftHost rightHost : Host.{u}} {leftScope rightScope : Scope.{u}}
  {parameter : Map X leftScope.total} {targetParameter : Map Y rightScope.total}
  {domain : Term leftScope.total russellUniverse.{u}} {targetDomain : Term rightScope.total russellUniverse.{u}}
  {change : Map X Y} {rank index : Nat}
  (anchor : Anchor parameter targetParameter change rank index)
  (left : RawTerm.code leftHost leftScope (.variable index) = some domain)
  (right : RawTerm.code rightHost rightScope (.variable index) = some targetDomain)

/-- The actual written domain selects the earlier cube anchor for this
positive binder. -/
abbrev anchoredDomain : At (source := domainAt domain parameter) (target := domainAt targetDomain targetParameter) change rank :=
  SignatureNativeFieldCubes.readMap anchor left right

theorem anchoredDomain_restrict {degree : Nat} (sub : CubeSub rank degree) :
    SignatureAlgebraMapCubes.restrict (anchoredDomain anchor left right) sub =
      anchoredDomain (anchor.restrict sub) left right :=
  SignatureNativeFieldCubes.readMap_restrict anchor left right sub

end Anchored


end
end NatCubical.Glue.Sections.SignatureNativeCoherentProduct
