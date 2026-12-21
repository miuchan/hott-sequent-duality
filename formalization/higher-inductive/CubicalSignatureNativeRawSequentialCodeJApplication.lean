import CubicalSignatureNativeRawNestedCodeJ
import CubicalSignatureNativeSequentialInstalledProducer
import CubicalSignatureNativeCodeJArgumentSpine
import CubicalSignatureNativeReboundCodeJResolution
import CubicalSignatureNativeRawIteratedReboundCodeJ

namespace NatCubical.Glue.Sections.SignatureNativeRawSequentialCodeJApplication

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureLexicalTypeClosure (Value)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixExpressions (Morphism)
open SignatureNativePrefixCodeJSource (Elimination readCodeJ)
open SignatureNativePrefixArityLimits (left right square)
open SignatureNativeArityMotionPullbacks (literalPullback)
open SignatureNativePrefixShapePullbacks (compatibility_pullback)
open SignatureNativeLocalizedPointSelection (Selection)
open SignatureNativeResolvedCodeJMember (ResolvedMember ProofMotive MotiveSearch)
open SignatureNativeRawNestedCodeJ (StrictReader)
open SignatureNativeDependentCodeJResolution (Prepared)
open SignatureNativeCommonArgumentSpine (Cut Payload LocalPayload)
open SignatureNativeSequentialArgumentSpine (State Refinement PositiveRead)
open SignatureNativeInstalledUniverseSpines (Functions Operands Operand parse)
open SignatureNativeRawTapeCompiler (ResolvedEndpoint)
open SignatureLexicalChartReindex (observeMember)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownDenominators (UniformFillers)

universe u

noncomputable section
set_option maxHeartbeats 1800000

variable {B : Context.{u}} {P Q : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}

private abbrev RefinedArgument (prior : Selection site) :=
  (next : Refinement prior) × Payload next.selection.resolution.toArgument

private abbrev RefinedLocal (prior : Selection site) :=
  (next : Refinement prior) × LocalPayload next.selection.resolution.arity

private def fromCut (chosen : Selection site) (source : RawTerm) :
    Cut chosen.resolution.toArgument → Option {m : ResolvedMember host site source // m.chosen = chosen}
  | .ordinary _ => none
  | .localPayload _ _ => none
  | .localized spelling payload => by
    classical
    exact if spelling = source then
      (((RawTerm.elaborate host scope source).bind Value.eraseCore).attach).bind fun checked =>
        match found : checked.val with
        | .member code value =>
          if names : ∀ X, (payload.family.family X).classify = (site.chart X).thenMap code then
            if observes : ∀ X, (chosen.select X).thenMap ((payload.value.map X).thenMap
                (Russell.classifyTotal (payload.family.family X)).value) = (site.chart X).thenMap (observeMember value) then
              some ⟨⟨chosen, payload, code, value, checked.property.trans (congrArg some found), names, observes⟩, rfl⟩
            else none
          else none
        | _ => none
    else none

/-- Reuse a previously consumed occurrence on the reached resolution.
    Its current projection and its original lexical member are checked. -/
def historyMember (chosen : Selection site) (history : List (Cut chosen.resolution.toArgument)) (source : RawTerm) :
    Option {m : ResolvedMember host site source // m.chosen = chosen} :=
  history.findSome? (fromCut chosen source)

theorem historyMember_available (chosen : Selection site) (history : List (Cut chosen.resolution.toArgument))
    {source : RawTerm} (payload : Payload chosen.resolution.toArgument)
    (present : Cut.localized source payload ∈ history)
    {code : Map scope.total russellUniverse.{u}} {member : SignatureSurface.MemberAt code}
    (checked : (RawTerm.elaborate host scope source).bind Value.eraseCore = some (.member code member))
    (names : ∀ X, (payload.family.family X).classify = (site.chart X).thenMap code)
    (observes : ∀ X, (chosen.select X).thenMap ((payload.value.map X).thenMap
      (Russell.classifyTotal (payload.family.family X)).value) = (site.chart X).thenMap (observeMember member)) :
    (historyMember (host := host) chosen history source).isSome := by
  classical
  unfold historyMember
  apply List.findSome?_isSome_iff.mpr
  refine ⟨.localized source payload, present, ?_⟩
  simp only [fromCut, ite_true]
  rw [Option.attach_eq_some _ ⟨.member code member, checked⟩, Option.bind_some]
  simp only [dite_eq_left names, dite_eq_left observes, Option.isSome_some]

private def dependentArgument {start motive method reached proof : RawTerm}
    {found : Elimination host scope start motive method reached proof}
    (opened : ProofMotive (site := site) found) (methodValue : ResolvedMember host site method) :
    Option (RefinedArgument methodValue.chosen) :=
  (SignatureNativeRawNestedCodeJ.prepare opened methodValue).map fun later =>
    let next := Refinement.ofSection methodValue.chosen later.later later.laterSupported later.laterSelect later.laterSelect_over
    ⟨next, ⟨later.resultDisplay, later.resultMotion, later.roof.read, later.roof_over⟩⟩

/-- Resolve the later written J using the already consumed method on
    the whole reached arity. Earlier cuts remain available to the driver. -/
def readDependent (motives : MotiveSearch host site) (prior : Selection site) (history : List (Cut prior.resolution.toArgument)) :
    RawTerm → Option (RefinedArgument prior)
  | .codeJ start motive method reached proof =>
    (historyMember prior history method).bind fun previous =>
      (readCodeJ host scope start motive method reached proof).bind fun found =>
        motives found fun opened =>
          (dependentArgument opened previous.val).map fun next => previous.property ▸ next
  | _ => none

private def merge (prior later : Selection site) : Refinement prior := by
  let leftSide := prior.resolution.toArgument
  let rightSide := later.resolution.toArgument
  let resolution := SignatureNativeResolutionLocalization.reindex later.resolution leftSide
  have support : P.Supported resolution.arity := fun a b fib =>
    compatibility_pullback (P.pullback a b fib).1.cone leftSide rightSide (prior.supported a b fib)
      (later.supported a b fib) (P.generated_supported site.generated a b fib)
  let fits := fun X => (prior.over X).trans (later.over X).symm
  let select := fun X => (literalPullback (leftSide.map X) (rightSide.map X)).lift
    (prior.select X) (later.select X) (fits X)
  exact ⟨resolution, support, select, fun X =>
    (literalPullback (leftSide.map X) (rightSide.map X)).lift_left (prior.select X) (later.select X) (fits X)⟩

private abbrev arrival (prior later : Selection site) :
    Morphism (merge prior later).selection.resolution.arity later.resolution.arity :=
  right prior.resolution.toArgument later.resolution.toArgument

private def addIndependent {source : RawTerm} (prior : Selection site) (member : ResolvedMember host site source) :
    RefinedArgument prior :=
  let next := merge prior member.chosen
  ⟨next, member.payload.pull next.selection.resolution.toArgument (arrival prior member.chosen)
    (Morphism.ext (funext (square prior.resolution.toArgument member.chosen.resolution.toArgument))).symm⟩

private def addLocal (prior later : Selection site) (member : LocalPayload later.resolution.arity) : RefinedLocal prior :=
  ⟨merge prior later, member.pull (arrival prior later)⟩

private def reboundStart (functions : Functions host site) (operands : Operands host site)
    {method : RawTerm} (previous : ResolvedMember host site method) (start : RawTerm) :
    Option (RefinedLocal previous.chosen) :=
  (SignatureNativeCodeJArgumentSpine.occurrences start).findSome? fun located => by
    classical
    exact if same : method = located.argument then by
      subst method
      exact (readCodeJ host scope start (.variable 1) located.argument start (.codeRefl start)).bind fun original =>
        (SignatureNativeReboundCodeJResolution.read located previous original functions operands).map fun result =>
          ⟨result.refinement, result.payload⟩
    else none

private def reboundPath (paths : SignatureNativeInstalledCodePathSpines.Functions host site)
    (operands : Operands host site) {method : RawTerm}
    (previous : ResolvedMember host site method) (start endpoint proof : RawTerm) :
    Option (RefinedLocal previous.chosen) :=
  (SignatureNativeCodeJArgumentSpine.occurrences proof).findSome? fun located => by
    classical
    exact if same : method = located.argument then by
      subst method
      exact (readCodeJ host scope start (.variable 1) located.argument endpoint proof).bind fun original =>
        (SignatureNativeReboundCodeJResolution.readPath located previous original paths operands).map fun result =>
          ⟨result.refinement, result.payload⟩
    else none

private def rebound (paths : SignatureNativeInstalledCodePathSpines.Functions host site)
    (functions : Functions host site) (operands : Operands host site)
    {method : RawTerm} (previous : ResolvedMember host site method) (start endpoint proof : RawTerm) :
    Option (RefinedLocal previous.chosen) := by
  classical
  let reflected := if endpoint = start ∧ proof = .codeRefl start then
    reboundStart functions operands previous start else none
  exact reflected.orElse fun _ => reboundPath paths operands previous start endpoint proof

/-- Try a genuinely variable start over the live resolved argument
    before falling back to a method in the original lexical context. -/
def readRebound (strict : SignatureNativeRawNestedCodeJ.StrictReader host site) (motives : MotiveSearch host site)
    (paths : SignatureNativeInstalledCodePathSpines.Functions host site)
    (functions : Functions host site) (operands : Operands host site)
    (prior : Selection site) (history : List (Cut prior.resolution.toArgument)) :
    RawTerm → Option (RefinedLocal prior)
  | .codeJ start (.variable 1) method reached proof =>
    ((historyMember prior history method).bind fun previous =>
      (rebound paths functions operands previous.val start reached proof).map fun result => previous.property ▸ result).orElse
      fun _ => (SignatureNativeRawNestedCodeJ.read strict motives method).bind fun previous =>
        (rebound paths functions operands previous start reached proof).map fun result =>
          addLocal prior result.1.selection result.2
  | _ => none

private def reader (strict : SignatureNativeRawNestedCodeJ.StrictReader host site) (motives : MotiveSearch host site)
    (paths : SignatureNativeInstalledCodePathSpines.Functions host site)
    (functions : Functions host site) (decoded : SignatureNativeInstalledDecodedSpines.Functions host site)
    (operands : Operands host site) (oldCodes : SignatureNativeMotiveMatching.Slots host site) :
    SignatureNativeSequentialInstalledProducer.Readers host site :=
  fun {_} _ {_ _ _ _} state _ source =>
    match readRebound strict motives paths functions operands state.selection state.history source with
    | some next => some (PositiveRead.refinedLocal next.1 next.2)
    | none =>
      let candidate := (readDependent motives state.selection state.history source).orElse fun _ =>
        (SignatureNativeRawNestedCodeJ.read strict motives source).map (addIndependent state.selection)
      match candidate with
      | some next => some (PositiveRead.refined next.1 next.2)
      | none =>
        let iterated := SignatureNativeRawIteratedReboundCodeJ.read functions paths decoded operands oldCodes strict motives source
        (iterated.map fun result =>
          let next := addLocal state.selection result.chosen result.localValue.value
          PositiveRead.refinedLocal next.1 next.2).orElse fun _ => some PositiveRead.ordinary

private def withInfinitaryMethod : Operand → Bool
  | .positive (.infinitaryApply (.codeJ _ (.infinitaryProduct _ _) _ _ _) _) => true
  | .positive (.codeJ _ _ (.infinitaryApply (.codeJ _ (.infinitaryProduct _ _) _ _ _) _) _ _) => true
  | _ => false

def needsSequentialResolution (source : RawTerm) : Bool :=
  ((SignatureNativeCodeJArgumentSpine.occurrences source).any fun which =>
    match which.method with
    | .codeJ _ _ _ _ _ => true
    | _ => false) || (parse source).any fun (_, operands) => operands.any withInfinitaryMethod

theorem needsSequentialResolution_infinitary {source start body method reached proof : RawTerm}
    {address typeToken token : Nat} {operands : List Operand}
    (parsed : parse source = some (address, operands))
    (present : .positive (.infinitaryApply (.codeJ start (.infinitaryProduct typeToken body) method reached proof) token) ∈ operands) :
    needsSequentialResolution source := by
  have found : operands.any withInfinitaryMethod = true := List.any_eq_true.mpr ⟨_, present, rfl⟩
  simp [needsSequentialResolution, parsed, Option.any, found]

/-- Continue an installed mixed application with the real sequential
    refinements introduced by its original written code eliminators. -/
def query (strict : SignatureNativeRawNestedCodeJ.StrictReader host site) (motives : MotiveSearch host site)
    (paths : SignatureNativeInstalledCodePathSpines.Functions host site)
    (functions : Functions host site) (decoded : SignatureNativeInstalledDecodedSpines.Functions host site)
    (operands : Operands host site) (oldCodes : SignatureNativeMotiveMatching.Slots host site)
    (source : RawTerm) :
    Option (ResolvedEndpoint host site source) :=
  if needsSequentialResolution source then
    let original : Selection site := ⟨⟨site.input, Morphism.id _, fun X =>
      UniformFillers.identity (site.input.space X) Cofibrations.original⟩,
      P.generated_supported site.generated, fun _ => Map.identityMap _, fun _ => rfl⟩
    SignatureNativeSequentialInstalledProducer.read functions operands original
      (reader strict motives paths functions decoded operands oldCodes) source
  else none

end
end NatCubical.Glue.Sections.SignatureNativeRawSequentialCodeJApplication
