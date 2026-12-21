import CubicalSignatureNativeInstalledUniverseSpines

namespace NatCubical.Glue.Sections.SignatureNativeInstalledUniverseSpineReplay

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term MemberAt)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm RawType)
open SignatureLexicalTypeClosure (TypeForm Value)
open SignatureLargeApplication (Over weakenTerm)
open SignatureLargeFormations (Formed)
open SignatureKaposiKovacsDisplayedProductRecursion (Recipe)
open SignatureKaposiKovacsTerminalSpines (Section)
open SignatureKaposiKovacsLargeGuardedFields (Graph universeName)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeMixedRecipeCompiler (Opening Positive)
open SignatureNativeInstalledUniverseSpines (Operand apply)
open SignatureNativePrefixProductSpineSections (applyGraph evaluateGraph openPositive openExternal)
open SignatureNativePrefixExternalBindings (oldInput)
open SignatureKaposiKovacsScopedVariableReplay (code_iff_erase)
open SignatureNativeMixedHeadInstallation (freshGraph)
open SignatureNativeFreshPositiveUniverseTape (Route)
open SignatureNativeFreshExternalUniverseTape (CertifiedRead)
open SignatureNativePrefixProductBinderSections (fresh_reads)

universe u

noncomputable section

def cut {A Γ : Context.{u}} {domain : Fibrant.{u+1,u} A} (body : TypeForm domain.family.total)
    (parameters : Map Γ A) (fn : Term Γ (Formed.product domain body.formed).total)
    (fnOver : Over (Formed.product domain body.formed).projection parameters fn)
    (argument : Term Γ domain.family.total) (argOver : Over domain.family.projection parameters argument) :
    Section Γ body :=
  ⟨argument.name, SignatureLargeApplication.apply parameters body.formed fn fnOver argument argOver,
    SignatureLargeApplication.apply_at parameters body.formed fn fnOver argument argOver⟩

def universeCode {A Γ : Context.{u}} (value : Section Γ (TypeForm.universeType (Γ := A))) :
    Term Γ russellUniverse.{u} :=
  value.term.follow ⟨fun point => point.2, fun _ _ => rfl⟩


section Evaluation

variable {A Γ S T D : Context.{u}} {domain : Fibrant.{u+1,u} A}

private theorem apply_names (body : Formed domain.family.total) {first last : Map D A}
    {fn₁ fn₂ : Term D (Formed.product domain body).total}
    {arg₁ arg₂ : Term D domain.family.total}
    (over₁ : Over (Formed.product domain body).projection first fn₁)
    (over₂ : Over (Formed.product domain body).projection last fn₂)
    (at₁ : Over domain.family.projection first arg₁) (at₂ : Over domain.family.projection last arg₂)
    (sameFn : fn₁.name = fn₂.name) (sameArg : arg₁.name = arg₂.name) :
    (SignatureLargeApplication.apply first body fn₁ over₁ arg₁ at₁).name =
      (SignatureLargeApplication.apply last body fn₂ over₂ arg₂ at₂).name := by
  cases body <;> apply Map.equal_of_apply_eq <;> intro d point <;>
    exact DependentProduct.evaluate_eq
      (congrArg (fun map => map.apply point) sameFn) (congrArg (fun map => map.apply point) sameArg)
      ((at₁ point).trans (over₁ point).symm) ((at₂ point).trans (over₂ point).symm)

private theorem cut_reads (body : TypeForm domain.family.total) {oldChart : Map S A}
    (prior : Map T S) (openedChart : Map T domain.family.total)
    (openedOver : openedChart.thenMap domain.family.projection = prior.thenMap oldChart)
    (original : Map S (Formed.product domain body.formed).total)
    (originalOver : original.thenMap (Formed.product domain body.formed).projection = oldChart)
    {parameters : Map Γ A} (fn : Term Γ (Formed.product domain body.formed).total)
    (fnOver : Over (Formed.product domain body.formed).projection parameters fn)
    (argument : Term Γ domain.family.total) (argOver : Over domain.family.projection parameters argument)
    (current : Map D Γ) (entered : Map D T)
    (readsFn : current.thenMap fn.name = (entered.thenMap prior).thenMap original)
    (readsArg : current.thenMap argument.name = entered.thenMap openedChart) :
    current.thenMap (cut body parameters fn fnOver argument argOver).term.name =
      entered.thenMap (evaluateGraph domain body prior openedChart openedOver original originalOver).value := by
  let genericFn := Term.named (prior.thenMap original)
  let genericArg := Term.named openedChart
  let genericFnOver : Over (Formed.product domain body.formed).projection (prior.thenMap oldChart) genericFn :=
    fun point => congrArg (fun map => map.apply (prior.apply point)) originalOver
  let genericArgOver : Over domain.family.projection (prior.thenMap oldChart) genericArg :=
    fun point => congrArg (fun map => map.apply point) openedOver
  exact (SignatureLargeApplication.apply_weaken parameters body.formed fn fnOver argument argOver current).symm.trans
    ((apply_names body.formed (first := current.thenMap parameters)
      (last := entered.thenMap (prior.thenMap oldChart))
      (fn₁ := weakenTerm current fn) (fn₂ := weakenTerm entered genericFn)
      (arg₁ := weakenTerm current argument) (arg₂ := weakenTerm entered genericArg)
      (fun point => fnOver (current.apply point)) (fun point => genericFnOver (entered.apply point))
      (fun point => argOver (current.apply point)) (fun point => genericArgOver (entered.apply point))
      readsFn readsArg).trans
      (SignatureLargeApplication.apply_weaken (prior.thenMap oldChart) body.formed genericFn genericFnOver
        genericArg genericArgOver entered))

end Evaluation

section Replay

variable {B : Context.{u}} {P : Prefix B} {D : Context.{u}}

set_option genSizeOf false in
/-- Each beta step uses the operand selected by the ordinary lexical checker
    and the corresponding native arity, in the same order as the installed opening. -/
inductive Replay (host : Host.{u}) (current : Scope.{u}) (chart : Map D current.total) (X : P.models.Obj) :
    {scope : Scope.{u}} → {written : RawType} → {formed : TypeForm scope.total} →
    {recipe : Recipe host scope written formed} → {site : Site P.paths scope} →
    {lastScope : Scope.{u}} → {lastType : RawType} → {lastForm : TypeForm lastScope.total} →
    {terminal : Recipe host lastScope lastType lastForm} → {last : Site P.paths lastScope} →
    Opening host P recipe site terminal last → RawTerm → List Operand →
    Map D (site.input.space X) → Map D (last.input.space X) →
    Section current.total formed → Section current.total lastForm → Type (u+3) where
  | done {scope written formed} {recipe : Recipe host scope written formed} {site : Site P.paths scope}
      {source : RawTerm} {arity : Map D (site.input.space X)} {value : Section current.total formed} :
    Replay host current chart X (.done recipe site) source [] arity arity value value
  | positive {scope domain body code codomain} {site : Site P.paths scope}
      {read : RawTerm.code host scope domain = some code} {tail : Recipe host (scope.decoded code) body codomain}
      {chosen : Positive host site domain code} {lastScope lastType lastForm}
      {terminal : Recipe host lastScope lastType lastForm} {last : Site P.paths lastScope}
      {opening : Opening host P tail chosen.opened terminal last}
      {source raw : RawTerm} {args : List Operand} {inferred : Value current.total}
      {arity : Map D (site.input.space X)} {entered : Map D (chosen.opened.input.space X)}
      {resultArity : Map D (last.input.space X)}
      {fn : Section current.total (.inductiveProduct code codomain)}
      {result : Section current.total lastForm}
      (argument : Term current.total (Russell.decodeFibrant code.name).family.total)
      (over : Over (Russell.decodeFibrant code.name).family.projection fn.parameter argument)
      (operandReads : RawTerm.elaborate host current raw = some inferred)
      (cutReads : Value.positiveApply host.identity fn.value inferred =
        some (cut codomain fn.parameter fn.term fn.over argument over).value)
      (prior : entered.thenMap (chosen.prior.map X) = arity)
      (argumentChart : chart.thenMap argument.name = entered.thenMap (chosen.opened.chart X))
      (next : Replay host current chart X opening (.positiveApply source raw) args entered resultArity
        (cut codomain fn.parameter fn.term fn.over argument over) result) :
    Replay host current chart X (.positive read tail chosen opening) source (.positive raw :: args)
      arity resultArity fn result
  | external {scope token body domain codomain} {site : Site P.paths scope}
      {read : host.external.type scope.base token = some domain}
      {tail : Recipe host (scope.underExternal domain) body codomain} {lastScope lastType lastForm}
      {terminal : Recipe host lastScope lastType lastForm} {last : Site P.paths lastScope}
      {opening : Opening host P tail (site.externalBinder domain) terminal last}
      {source : RawTerm} {raw : Nat} {args : List Operand}
      {arity : Map D (site.input.space X)} {entered : Map D ((site.externalBinder domain).input.space X)}
      {resultArity : Map D (last.input.space X)}
      {fn : Section current.total (.externalProduct (domain.reindex scope.parameters) codomain)}
      {result : Section current.total lastForm}
      (argument : Term current.total (domain.reindex scope.parameters).family.total)
      (over : Over (domain.reindex scope.parameters).family.projection fn.parameter argument)
      (cutReads : host.largeApply current fn.value raw =
        some (cut codomain fn.parameter fn.term fn.over argument over).value)
      (prior : entered.thenMap ((oldInput site.parameter domain).map X) = arity)
      (argumentChart : chart.thenMap argument.name = entered.thenMap ((site.externalBinder domain).chart X))
      (next : Replay host current chart X opening (.externalApply source raw) args entered resultArity
        (cut codomain fn.parameter fn.term fn.over argument over) result) :
    Replay host current chart X (.external site read tail opening) source (.external raw :: args)
      arity resultArity fn result

namespace Replay

variable {host : Host.{u}} {current : Scope.{u}} {chart : Map D current.total} {X : P.models.Obj}
  {scope : Scope.{u}} {written : RawType} {formed : TypeForm scope.total}
  {recipe : Recipe host scope written formed} {site : Site P.paths scope}
  {lastScope : Scope.{u}} {lastType : RawType} {lastForm : TypeForm lastScope.total}
  {terminal : Recipe host lastScope lastType lastForm} {last : Site P.paths lastScope}
  {opening : Opening host P recipe site terminal last} {source : RawTerm} {args : List Operand}
  {arity : Map D (site.input.space X)} {resultArity : Map D (last.input.space X)}
  {fn : Section current.total formed} {result : Section current.total lastForm}
  (replay : Replay host current chart X opening source args arity resultArity fn result)

include replay in
/-- Every prefix is read by the ordinary elaborator at its literal source
    position, so the resulting value belongs to the complete application. -/
theorem checked (initial : RawTerm.elaborate host current source = some fn.value) :
    RawTerm.elaborate host current (apply source args) = some result.value := by
  induction replay with
  | done => exact initial
  | positive _ _ operandReads cutReads _ _ _ ih =>
    apply ih
    rw [RawTerm.elaborate, initial, operandReads]
    exact cutReads
  | external _ _ cutReads _ _ _ ih =>
    apply ih
    rw [RawTerm.elaborate, initial]
    exact cutReads

include replay in
/-- The ordinary lexical result at the given chart is the installed
    graph evaluated at the complete native argument arity. -/
theorem observes (graph : Graph formed (site.chart X))
    (initial : chart.thenMap fn.term.name = arity.thenMap graph.value) :
    chart.thenMap result.term.name = resultArity.thenMap (applyGraph opening X graph).value := by
  induction replay with
  | done => exact initial
  | positive argument over _ _ prior argumentChart _ ih =>
    apply ih (openPositive _ _ X graph)
    refine cut_reads _ _ _ _ _ _ _ _ argument over _ _ ?_ argumentChart
    rw [prior]
    exact initial
  | external argument over _ prior argumentChart _ ih =>
    apply ih (openExternal _ _ _ X graph)
    refine cut_reads _ _ _ _ _ _ _ _ argument over _ _ ?_ argumentChart
    rw [prior]
    exact initial

variable {universeOpening : Opening host P recipe site (.universeType lastScope) last}
  {codeResult : Section current.total (TypeForm.universeType (Γ := lastScope.total))}
  (universeReplay : Replay host current chart X universeOpening source args arity resultArity fn codeResult)

include universeReplay in
theorem universe_checked (initial : RawTerm.elaborate host current source = some fn.value) :
    RawTerm.code host current (apply source args) = some (universeCode codeResult) := by
  apply code_iff_erase.mpr
  rw [universeReplay.checked initial]
  rfl

include universeReplay in
/-- Projecting the final term to the universe reads the whole classifier
    rather than only its underlying decoded carrier. -/
theorem universe_observes (graph : Graph formed (site.chart X))
    (initial : chart.thenMap fn.term.name = arity.thenMap graph.value) :
    chart.thenMap (universeCode codeResult).name =
      resultArity.thenMap (universeName (applyGraph universeOpening X graph)) :=
  congrArg (fun (name : Map D (TypeForm.universeType (Γ := lastScope.total)).formed.total) =>
    name.thenMap (⟨fun point => point.2, fun _ _ => rfl⟩ :
      Map (TypeForm.universeType (Γ := lastScope.total)).formed.total russellUniverse.{u}))
    (universeReplay.observes graph initial)

end Replay
end Replay

section Installed

open SignatureNativeInstalledUniverseSpines
  (Program Cursor reachedRestriction Operands specialize specializeProgram resultFamily result_generic readProgram readProgram_replays)
open SignatureNativePrefixRestrictions (Restriction)

variable {B : Context.{u}} {P Q : Prefix B} {host : Host.{u}} {scope current : Scope.{u}}
  {site : Site P.paths scope} {finish : Site Q.paths current} {written : RawType}
  (program : Program host site written) (route : Route program.head.bound finish)
  {reached : Cursor (reachedRestriction program route) program.terminal finish}
  (base : Map current.base scope.base) (operands : Operands host finish) (slot : Nat) (arguments : List Operand)
  {fn : Section current.total program.form}
  {result : Section current.total (TypeForm.universeType (Γ := program.terminalScope.total))}
  (start : ∀ X : Q.models.Obj, Map (finish.input.space X) (site.input.space (route.restriction.functor.obj X).old))

/-- The installed function starts at the retained arity in its original scope. -/
def initialCursor : Cursor (reachedRestriction program route) site finish :=
  ⟨route.arity.thenMap (Restriction.composeShape program.restriction route.restriction site.input), base⟩

theorem specializeProgram_eq : specializeProgram program route base operands arguments =
    specialize (reachedRestriction program route) (program.coordinates.thenDo route.coordinates) operands
      program.steps (initialCursor program route base) arguments := rfl

/-- Individual model charts can use independent proofs of their cut
    comparisons. The ordinary lexical reading determines a common code. -/
theorem readProgram_of_model_cuts
    (selected : specializeProgram program route base operands arguments = some reached)
    (initial : RawTerm.elaborate host current (.variable slot) = some fn.value)
    (initialName : ∀ X, (finish.chart X).thenMap fn.term.name =
      (start X).thenMap (freshGraph program.lowered (route.restriction.functor.obj X)).value)
    (cuts : ∀ X : Q.models.Obj, ∃ output, Nonempty (Replay host current (finish.chart X)
      (route.restriction.functor.obj X).old program.steps (.variable slot) arguments (start X) (reached.arity.map X)
      fn output)) :
    ∃ accepted : CertifiedRead host finish (apply (.variable slot) arguments),
      readProgram program route base operands slot arguments = some accepted := by
  obtain ⟨reference, ⟨terminalReplay⟩⟩ := cuts Q.terminal.obj
  have checkedCall := terminalReplay.universe_checked initial
  have agrees : ∀ X, ((resultFamily program route reached).family X).classify =
      (finish.chart X).thenMap (universeCode reference).name := by
    intro X
    obtain ⟨output, ⟨replay⟩⟩ := cuts X
    have same := Option.some.inj ((replay.universe_checked initial).symm.trans checkedCall)
    rw [← same, result_generic]
    exact (replay.universe_observes _ (initialName X)).symm
  exact ⟨_, readProgram_replays program route reached base operands slot arguments selected checkedCall agrees⟩

/-- The complete lexical classifier agreement follows from the original
    function read and the individual positive and external cut charts. -/
theorem readProgram_of_cuts
    (selected : specializeProgram program route base operands arguments = some reached)
    (initial : RawTerm.elaborate host current (.variable slot) = some fn.value)
    (initialName : ∀ X, (finish.chart X).thenMap fn.term.name =
      (start X).thenMap (freshGraph program.lowered (route.restriction.functor.obj X)).value)
    (cuts : ∀ X : Q.models.Obj, Replay host current (finish.chart X) (route.restriction.functor.obj X).old
      program.steps (.variable slot) arguments (start X) (reached.arity.map X) fn result) :
    ∃ accepted : CertifiedRead host finish (apply (.variable slot) arguments),
      readProgram program route base operands slot arguments = some accepted :=
  readProgram_of_model_cuts program route base operands slot arguments start selected initial initialName
    (fun X => ⟨result, ⟨cuts X⟩⟩)

variable (freshOperands : Operands host program.head.bound)
  {freshReached : Cursor (reachedRestriction program (Route.identity program.head.bound))
    program.terminal program.head.bound}
  {freshResult : Section (scope.bind program.form).total (TypeForm.universeType (Γ := program.terminalScope.total))}

/-- Immediately after installation the ordinary variable read and its
    initial graph equation both follow from the installation itself. -/
theorem readFreshProgram_of_cuts
    (selected : specializeProgram program (Route.identity program.head.bound) (Map.identityMap scope.base)
      freshOperands arguments = some freshReached)
    (cuts : ∀ X : program.head.next.models.Obj, Replay host (scope.bind program.form) (program.head.bound.chart X)
      X.old program.steps (.variable 0) arguments (Map.identityMap _) (freshReached.arity.map X)
      (Section.fresh program.form) freshResult) :
    ∃ accepted : CertifiedRead host program.head.bound (apply (.variable 0) arguments),
      readProgram program (Route.identity program.head.bound) (Map.identityMap scope.base)
        freshOperands 0 arguments = some accepted :=
  readProgram_of_cuts program (Route.identity program.head.bound) (Map.identityMap scope.base) freshOperands 0 arguments
    (fun _ => Map.identityMap _) selected (fresh_reads program.form) (fun _ => rfl) cuts

end Installed

section ExternalCursor

open SignatureExternalProducts (Argument)
open SignatureNativeInstalledUniverseSpines (Cursor)
open SignatureNativePrefixExpressions (Morphism external)
open SignatureNativePrefixExternalBindings (externalMap externalProjection newParameter)
open SignatureNativePrefixRestrictions (Restriction)
open SignatureNativeFreshPositiveUniverseTape (restrictedLift restrictedLift_left restrictedLift_right)
open SignatureLargeApplication (externalArgument externalArgument_at)

variable {B : Context.{u}} {P Q : Prefix B} {host : Host.{u}} {scope current : Scope.{u}}
  {site : Site P.paths scope} {finish : Site Q.paths current}
  (restriction : Restriction P Q) (cursor : Cursor restriction site finish)
  (domain : Fibrant.{u+1,u} scope.base) (argument : Argument (domain.reindex cursor.base))

private def externalValue : Morphism finish.input (restriction.shape (external P.paths domain.family.total)) :=
  let named := externalArgument cursor.base domain argument
  let fixed : Morphism (external Q.paths domain.family.total) (restriction.shape (external P.paths domain.family.total)) :=
    ⟨fun _ => Map.identityMap _, fun _ => rfl, fun _ => rfl⟩
  (finish.parameter.thenMap (externalMap named.name)).thenMap fixed

abbrev ExternalFits :=
  ∀ X, (cursor.arity.map X).thenMap ((restriction.morphism site.parameter).map X) =
    ((externalValue restriction cursor domain argument).map X).thenMap
      ((restriction.morphism (externalProjection domain)).map X)

/-- The two pullback legs agree whenever the current cursor reads the
    retained external parameter. -/
theorem externalFits_of_parameters (same : ∀ X,
    (cursor.arity.map X).thenMap (site.parameter.map (restriction.functor.obj X)) =
      (finish.parameter.map X).thenMap cursor.base) : ExternalFits restriction cursor domain argument := by
  intro X
  exact (same X).trans (Map.equal_of_apply_eq fun point =>
    (externalArgument_at cursor.base domain argument ((finish.parameter.map X).apply point)).symm)

variable (fits : ExternalFits restriction cursor domain argument)

/-- The chosen external argument determines both coordinates of the
    literal pullback used by the scanner. -/
def externalCursor : Cursor restriction (site.externalBinder domain) finish :=
  ⟨restrictedLift restriction site.parameter (externalProjection domain) cursor.arity
    (externalValue restriction cursor domain argument) fits, (externalArgument cursor.base domain argument).name⟩

theorem externalCursor_prior (X : Q.models.Obj) :
    ((externalCursor restriction cursor domain argument fits).arity.map X).thenMap
      ((restriction.morphism (oldInput site.parameter domain)).map X) = cursor.arity.map X :=
  restrictedLift_left restriction site.parameter (externalProjection domain) cursor.arity
    (externalValue restriction cursor domain argument) fits X

theorem externalCursor_parameter (X : Q.models.Obj) :
    ((externalCursor restriction cursor domain argument fits).arity.map X).thenMap
      ((restriction.morphism (newParameter site.parameter domain)).map X) =
      (finish.parameter.map X).thenMap (externalCursor restriction cursor domain argument fits).base :=
  restrictedLift_right restriction site.parameter (externalProjection domain) cursor.arity
    (externalValue restriction cursor domain argument) fits X

/-- The original argument chart is determined by the earlier lexical
    coordinates and the argument's value in the external domain. -/
theorem externalCursor_chart (X : Q.models.Obj) (parameter : Map current.total scope.total)
    (prior : (finish.chart X).thenMap parameter =
      (cursor.arity.map X).thenMap (site.chart (restriction.functor.obj X)))
    (lexicalArgument : Term current.total (domain.reindex scope.parameters).family.total)
    (over : Over (domain.reindex scope.parameters).family.projection parameter lexicalArgument)
    (selected : ((finish.chart X).thenMap lexicalArgument.name).thenMap (scope.underExternal domain).parameters =
      (finish.parameter.map X).thenMap (externalCursor restriction cursor domain argument fits).base) :
    (finish.chart X).thenMap lexicalArgument.name =
      ((externalCursor restriction cursor domain argument fits).arity.map X).thenMap
        ((site.externalBinder domain).chart (restriction.functor.obj X)) := by
  let entered := (externalCursor restriction cursor domain argument fits).arity.map X
  let past := restriction.functor.obj X
  let opened := (site.externalBinder domain).chart past
  have readsPrior : ((finish.chart X).thenMap lexicalArgument.name).thenMap
      (domain.reindex scope.parameters).family.projection =
      (entered.thenMap opened).thenMap (domain.reindex scope.parameters).family.projection :=
    ((Map.equal_of_apply_eq fun point => over ((finish.chart X).apply point)).trans prior).trans
      ((congrArg entered.thenMap (site.external_chart_old domain past)).trans
        (congrArg (fun map => map.thenMap (site.chart past))
          (externalCursor_prior restriction cursor domain argument fits X))).symm
  have readsArgument : ((finish.chart X).thenMap lexicalArgument.name).thenMap (scope.underExternal domain).parameters =
      (entered.thenMap opened).thenMap (scope.underExternal domain).parameters :=
    selected.trans ((congrArg entered.thenMap ((site.externalBinder domain).over past)).trans
      (externalCursor_parameter restriction cursor domain argument fits X)).symm
  apply Map.equal_of_apply_eq
  intro d point
  exact (domain.family.reindexLift scope.parameters).ext
    (congrArg (fun map => map.apply point) readsPrior) (congrArg (fun map => map.apply point) readsArgument)

/-- The scanner follows this exact pullback on a successful host lookup. -/
theorem externalStep_replays (token : Nat)
    (found : host.external.term current.base token = some ⟨domain.reindex cursor.base, argument⟩) :
    cursor.externalStep (host := host) restriction domain token =
      some (externalCursor restriction cursor domain argument fits) := by
  classical
  change (((host.external.term current.base token).bind fun chosen =>
    if agrees : chosen.1 = domain.reindex cursor.base then some (agrees ▸ chosen.2) else none).bind
    fun selected => if same : ExternalFits restriction cursor domain selected then
      some (externalCursor restriction cursor domain selected same) else none) = _
  rw [found, Option.bind_some, dite_eq_left rfl, Option.bind_some, dite_eq_left fits]

end ExternalCursor

section PositiveCursor

open SignatureNativeInstalledUniverseSpines (Cursor)
open SignatureNativePrefixExpressions (Morphism indices totals projection)
open SignatureNativePrefixRestrictions (Restriction)
open SignatureNativePrefixSourceIdentity (CodeRead)
open SignatureNativePrefixTermExpressions (Member nativeObservation)
open SignatureNativeRawMemberSlotTransport (MemberRead)
open SignatureNativeRawAutomaticDomains (domainsAtIndices)
open SignatureNativeRawMemberCarrierBridge (MatchingDomain selectDomain toMember)
open SignatureNativeFreshPositiveUniverseTape (restrictedLift restrictedLift_left restrictedLift_right)
open SignatureLargeApplication (decodedArgument decodedArgument_at)
open SignatureLexicalChartReindex (observeMember decodedMap_observe)
open SignaturePositiveApplicationRecheck (observed_conversion)

variable {B : Context.{u}} {P Q : Prefix B} {host : Host.{u}} {scope current : Scope.{u}}
  {site : Site P.paths scope} {finish : Site Q.paths current} {written source : RawTerm}
  (restriction : Restriction P Q) (coordinates : restriction.Coordinates) (cursor : Cursor restriction site finish)
  (domain : CodeRead host site written)

abbrev positiveIndex : Morphism finish.input (indices Q.paths) :=
  cursor.arity.thenMap (coordinates.index ▸ restriction.morphism domain.index)

variable (argument : Member host finish source)

private def positiveValue : Morphism finish.input (restriction.shape (totals P.paths)) :=
  coordinates.total.symm ▸ argument.native

abbrev PositiveFits :=
  ∀ X, (cursor.arity.map X).thenMap ((restriction.morphism domain.index).map X) =
    ((positiveValue restriction coordinates argument).map X).thenMap
      ((restriction.morphism (projection P.paths)).map X)

variable (fits : PositiveFits restriction coordinates cursor domain argument)

def positiveCursor : Cursor restriction (site.positiveBinder domain.code domain.index domain.agrees) finish :=
  ⟨restrictedLift restriction domain.index (projection P.paths) cursor.arity
    (positiveValue restriction coordinates argument) fits, cursor.base⟩

theorem positiveCursor_prior (X : Q.models.Obj) :
    ((positiveCursor restriction coordinates cursor domain argument fits).arity.map X).thenMap
      ((restriction.morphism (site.selectedOld domain.index)).map X) = cursor.arity.map X :=
  restrictedLift_left restriction domain.index (projection P.paths) cursor.arity
    (positiveValue restriction coordinates argument) fits X

theorem positiveCursor_member (X : Q.models.Obj) :
    ((positiveCursor restriction coordinates cursor domain argument fits).arity.map X).thenMap
      ((restriction.morphism (site.selectedMember domain.index)).map X) =
      (positiveValue restriction coordinates argument).map X :=
  restrictedLift_right restriction domain.index (projection P.paths) cursor.arity
    (positiveValue restriction coordinates argument) fits X

theorem positiveCursor_parameter (X : Q.models.Obj) :
    ((positiveCursor restriction coordinates cursor domain argument fits).arity.map X).thenMap
      ((site.positiveBinder domain.code domain.index domain.agrees).parameter.map (restriction.functor.obj X)) =
      (cursor.arity.map X).thenMap (site.parameter.map (restriction.functor.obj X)) :=
  congrArg (fun map => map.thenMap (site.parameter.map (restriction.functor.obj X)))
    (positiveCursor_prior restriction coordinates cursor domain argument fits X)

/-- The positive lexical cut reads the same complete argument as its
    native pullback when the carrier observations agree along ancestry. -/
theorem positiveCursor_chart (X : Q.models.Obj) (parameter : Map current.total scope.total)
    (priorChart : (finish.chart X).thenMap parameter =
      (cursor.arity.map X).thenMap (site.chart (restriction.functor.obj X)))
    {converted : MemberAt (parameter.thenMap domain.code.name)}
    (conversion : host.identity.member argument.member = some converted)
    (payload : (argument.native.map X).thenMap (nativeObservation (P := Q) X) =
      ((positiveValue restriction coordinates argument).map X).thenMap
        (nativeObservation (P := P) (restriction.functor.obj X))) :
    (finish.chart X).thenMap (decodedArgument parameter domain.code converted).name =
      ((positiveCursor restriction coordinates cursor domain argument fits).arity.map X).thenMap
        ((site.positiveBinder domain.code domain.index domain.agrees).chart (restriction.functor.obj X)) := by
  let chosenArity := (positiveCursor restriction coordinates cursor domain argument fits).arity.map X
  let chosenChart := (site.positiveBinder domain.code domain.index domain.agrees).chart (restriction.functor.obj X)
  let old := (Russell.decodeFibrant domain.code.name).family.projection
  let observe := (Russell.decoded.reindexFamilyMap domain.code.name).value
  let name := (finish.chart X).thenMap (decodedArgument parameter domain.code converted).name
  have readsOld : name.thenMap old = (chosenArity.thenMap chosenChart).thenMap old :=
    ((Map.equal_of_apply_eq (fun point => decodedArgument_at parameter domain.code converted ((finish.chart X).apply point))).trans
      priorChart).trans
      ((congrArg chosenArity.thenMap (site.positive_chart_old domain.code domain.index domain.agrees
        (restriction.functor.obj X))).trans
        (congrArg (fun map => map.thenMap (site.chart (restriction.functor.obj X)))
          (positiveCursor_prior restriction coordinates cursor domain argument fits X))).symm
  have readsPayload : name.thenMap observe = (chosenArity.thenMap chosenChart).thenMap observe :=
    (congrArg (((finish.chart X).thenMap converted.term.name).thenMap)
      (decodedMap_observe parameter domain.code.name)).trans
      ((congrArg (finish.chart X).thenMap (observed_conversion host.identity conversion)).trans
        ((argument.reads X).trans (payload.trans
          ((congrArg chosenArity.thenMap (site.positive_chart_payload domain.code domain.index domain.agrees
            (restriction.functor.obj X))).trans
            (congrArg (fun map => map.thenMap (nativeObservation (P := P) (restriction.functor.obj X)))
              (positiveCursor_member restriction coordinates cursor domain argument fits X))).symm)))
  apply Map.equal_of_apply_eq
  intro d point
  exact (Russell.decoded.reindexLift domain.code.name).ext
    (congrArg (fun map => map.apply point) readsOld) (congrArg (fun map => map.apply point) readsPayload)

/-- A selected native member at the checked dependent index gives the
    same positive cut used by the application scanner. -/
theorem positiveStep_replays (recorded : MemberRead host finish source) {selected : MatchingDomain recorded}
    (found : selectDomain recorded (domainsAtIndices recorded.type [positiveIndex restriction coordinates cursor domain]) =
      some selected)
    (compatible : PositiveFits restriction coordinates cursor domain (toMember recorded selected.code selected.fits)) :
    cursor.positiveStep restriction coordinates domain recorded =
      some (positiveCursor restriction coordinates cursor domain (toMember recorded selected.code selected.fits) compatible) := by
  classical
  change ((selectDomain recorded (domainsAtIndices recorded.type [positiveIndex restriction coordinates cursor domain])).bind
    fun chosen => let member := toMember recorded chosen.code chosen.fits
      if same : PositiveFits restriction coordinates cursor domain member then
        some (positiveCursor restriction coordinates cursor domain member same) else none) = _
  rw [found, Option.bind_some, dite_eq_left compatible]

end PositiveCursor

end
end NatCubical.Glue.Sections.SignatureNativeInstalledUniverseSpineReplay
