import CubicalSignatureNativePrefixLexicalSites
import CubicalSignatureKaposiKovacsLargeGuardedFields
import CubicalSignatureNativePrefixSourceIdentity

namespace NatCubical.Glue.Sections.SignatureNativePrefixProductBinderSections

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureSurface (Term)
open SignatureLargeFormations (Formed)
open SignatureLargeApplication (Over weakenTerm)
open SignatureLexicalTypeClosure (TypeForm Value)
open SignatureKaposiKovacsSyntax (Host Scope RawType RawTerm)
open SignatureKaposiKovacsLargeGuardedFields (Graph)
open SignatureKaposiKovacsTerminalSpines (Section)
open SignatureDeclaredVariableReplay (hereMap)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape Morphism)
open SignatureNativePrefixLexicalSites (Site)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)
open CubicalMaps (Iso)

universe u v x y

noncomputable section

section Relative

variable {K D E S : Presheaf.{u}} (domain : Map D K) (codomain : Map E D) (chart : Map S K)

abbrev Opened := domain.pullback chart

abbrev oldInput := domain.pullbackProjection chart
abbrev actualArgument := domain.pullbackForget chart

variable (body : Map (Opened domain chart) E)
  (over : body.thenMap codomain = actualArgument domain chart)

private def typedPoint {d e : Nat} (point : S.At d) (sub : CubeSub d e) (arg : D.At e)
    (fits : domain.apply arg = K.restrict (chart.apply point) sub) : (Opened domain chart).At e :=
  ⟨(S.restrict point sub, arg), fits.trans (chart.natural point sub)⟩

include over in
/-- Relative dependent abstraction ranges over every generalized
    argument of the actual pullback, at its original lexical base. -/
def curryMap : Map S (DependentProduct.displayed domain codomain).total where
  apply point := ⟨chart.apply point, {
    apply sub arg fits := body.apply (typedPoint domain chart point sub arg fits)
    atArgument sub arg fits := congrArg (fun move => move.apply (typedPoint domain chart point sub arg fits)) over
    natural sub arg fits next _ :=
      (body.natural (typedPoint domain chart point sub arg fits) next).trans
        (congrArg body.apply (Subtype.ext (Prod.ext (S.compose point sub next) rfl)))
    congruent same arg _ _ := congrArg body.apply (Subtype.ext (Prod.ext (S.congruent point same) rfl)) }⟩
  natural point sub := by
    let base := chart.natural point sub
    apply Sigma.ext base
    apply DependentProduct.Section.dependent_ext base
    intro e next arg before after
    exact congrArg body.apply (Subtype.ext (Prod.ext (S.compose point sub next).symm rfl))

variable {T : Presheaf.{v}} (atSite : Map T S) (argument : Map T D)
  (fits : argument.thenMap domain = atSite.thenMap chart)

/-- The chosen pair contains the current argument alongside the original
    site, including after cubical restriction. -/
def openArgument : Map T (Opened domain chart) where
  apply point := ⟨(atSite.apply point, argument.apply point), congrArg (fun move => move.apply point) fits⟩
  natural point sub := Subtype.ext (Prod.ext (atSite.natural point sub) (argument.natural point sub))

/-- Applying the curried graph at an actual dependent argument gives
    the body at the very same pullback point. -/
theorem curry_beta {d : Nat} (point : T.At d) :
    DependentProduct.evaluate ((curryMap domain codomain chart body over).apply (atSite.apply point))
      (argument.apply point) (congrArg (fun move => move.apply point) fits) =
    body.apply ((openArgument domain chart atSite argument fits).apply point) :=
  congrArg body.apply (Subtype.ext (Prod.ext (S.identity (atSite.apply point)) rfl))

/-- Substitution acts on opened arguments before abstraction. -/
def weakenOpened {T : Presheaf.{u}} (along : Map T S) :
    Map (Opened domain (along.thenMap chart)) (Opened domain chart) where
  apply point := ⟨(along.apply point.val.1, point.val.2), point.property⟩
  natural point sub := Subtype.ext (Prod.ext (along.natural point.val.1 sub) rfl)

theorem curry_weaken {T : Presheaf.{u}} (along : Map T S) :
    curryMap domain codomain (along.thenMap chart) ((weakenOpened domain chart along).thenMap body)
      (congrArg (weakenOpened domain chart along).thenMap over) =
      along.thenMap (curryMap domain codomain chart body over) := by
  apply Map.equal_of_apply_eq
  intro d point
  refine Sigma.ext ?_ ?_
  · rfl
  exact heq_of_eq (DependentProduct.Section.ext fun sub _ _ =>
    congrArg body.apply (Subtype.ext (Prod.ext (along.natural point sub).symm rfl)))

end Relative

section Native

variable {Γ S : Context.{u}} (domain : Fibrant.{u+1,u} Γ)
  (body : TypeForm domain.family.total) (chart : Map S Γ)

local notation "Body" => Graph body (actualArgument domain.family.projection chart)

private def abstractForm (codomain : Formed domain.family.total)
    (value : Map (Opened domain.family.projection chart) codomain.total)
    (over : value.thenMap codomain.projection = actualArgument domain.family.projection chart) :
    Map S (Formed.product domain codomain).total := by
  cases codomain <;> exact curryMap domain.family.projection _ chart value over

private abbrev abstractValue (opened : Body) := abstractForm domain chart body.formed opened.value opened.over

private theorem abstractForm_over (codomain : Formed domain.family.total)
    (value : Map (Opened domain.family.projection chart) codomain.total)
    (over : value.thenMap codomain.projection = actualArgument domain.family.projection chart) :
    (abstractForm domain chart codomain value over).thenMap (Formed.product domain codomain).projection = chart := by
  cases codomain <;> rfl

private abbrev abstractValue_over (opened : Body) :=
  abstractForm_over domain chart body.formed opened.value opened.over

def positive (code : Term Γ russellUniverse.{u})
    (body : TypeForm (Russell.decodeFibrant code.name).family.total)
    (opened : Graph body (actualArgument (Russell.decodeFibrant code.name).family.projection chart)) :
    Graph (.inductiveProduct code body) chart :=
  ⟨abstractValue (Russell.decodeFibrant code.name) body chart opened,
    abstractValue_over (Russell.decodeFibrant code.name) body chart opened⟩

def external (opened : Body) : Graph (.externalProduct domain body) chart :=
  ⟨abstractValue domain body chart opened, abstractValue_over domain body chart opened⟩

private theorem application_form_beta (codomain : Formed domain.family.total)
    (value : Map (Opened domain.family.projection chart) codomain.total)
    (over : value.thenMap codomain.projection = actualArgument domain.family.projection chart)
    {T : Context.{u}} (atSite : Map T S) (argument : Term T domain.family.total)
    (fits : Over domain.family.projection (atSite.thenMap chart) argument) :
    (SignatureLargeApplication.apply (atSite.thenMap chart) codomain
      (Term.named (atSite.thenMap (abstractForm domain chart codomain value over)))
      (fun point => congrArg (fun move => move.apply (atSite.apply point)) (abstractForm_over domain chart codomain value over))
      argument fits).name =
    (openArgument domain.family.projection chart atSite argument.name (Map.equal_of_apply_eq fits)).thenMap value := by
  cases codomain with
  | small formed =>
    apply Map.equal_of_apply_eq
    intro d point
    exact curry_beta domain.family.projection formed.family.projection chart value over atSite argument.name
      (Map.equal_of_apply_eq fits) point
  | large formed =>
    apply Map.equal_of_apply_eq
    intro d point
    exact curry_beta domain.family.projection formed.family.projection chart value over atSite argument.name
      (Map.equal_of_apply_eq fits) point

theorem positive_beta (code : Term Γ russellUniverse.{u})
    (body : TypeForm (Russell.decodeFibrant code.name).family.total)
    (opened : Graph body (actualArgument (Russell.decodeFibrant code.name).family.projection chart))
    {T : Context.{u}} (atSite : Map T S) (argument : Term T (Russell.decodeFibrant code.name).family.total)
    (fits : Over (Russell.decodeFibrant code.name).family.projection (atSite.thenMap chart) argument) :
    (SignatureLargeApplication.apply (atSite.thenMap chart) body.formed
      (Term.named (atSite.thenMap (positive chart code body opened).value))
      (fun point => congrArg (fun move => move.apply (atSite.apply point)) (positive chart code body opened).over)
      argument fits).name =
    (openArgument (Russell.decodeFibrant code.name).family.projection chart atSite argument.name
      (Map.equal_of_apply_eq fits)).thenMap opened.value :=
  application_form_beta (Russell.decodeFibrant code.name) chart body.formed opened.value opened.over atSite argument fits

theorem external_beta (opened : Body) {T : Context.{u}}
    (atSite : Map T S) (argument : Term T domain.family.total)
    (fits : Over domain.family.projection (atSite.thenMap chart) argument) :
    (SignatureLargeApplication.apply (atSite.thenMap chart) body.formed
      (Term.named (atSite.thenMap (external domain body chart opened).value))
      (fun point => congrArg (fun move => move.apply (atSite.apply point)) (external domain body chart opened).over)
      argument fits).name =
    (openArgument domain.family.projection chart atSite argument.name (Map.equal_of_apply_eq fits)).thenMap opened.value :=
  application_form_beta domain chart body.formed opened.value opened.over atSite argument fits

end Native

section ActualSites

open SignatureNativePrefixSourceIdentity (CodeRead)
open SignatureNativePrefixExternalBindings (reindexIso reindexIso_read_old reindexIso_read_external)
open SignatureNativeDependentSortDisplays (fibrant)

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  {scope : Scope.{u}} {site : Site P scope}

private def thenIso {A T R : Context.{u}} (first : Iso A T) (next : Iso T R) : Iso A R where
  forward := first.forward.thenMap next.forward
  backward := next.backward.thenMap first.backward
  backward_forward point := (congrArg first.backward.apply (next.backward_forward (first.forward.apply point))).trans
    (first.backward_forward point)
  forward_backward point := (congrArg next.forward.apply (first.forward_backward (next.backward.apply point))).trans
    (next.forward_backward point)

private def castChosen {A : Context.{u}} {first next : Fibrant.{u+1,u} A} (same : first = next) :
    Map first.family.total next.family.total :=
  same ▸ Map.identityMap _

private def castIso {A : Context.{u}} {first next : Fibrant.{u+1,u} A} (same : first = next) :
    Iso first.family.total next.family.total where
  forward := castChosen same
  backward := castChosen same.symm
  backward_forward point := by cases same; rfl
  forward_backward point := by cases same; rfl

private theorem castChosen_over {A : Context.{u}} {first next : Fibrant.{u+1,u} A} (same : first = next) :
    (castChosen same).thenMap next.family.projection = first.family.projection := by
  cases same
  rfl

section Positive

variable {host : Host.{u}} {written : RawTerm} (selected : CodeRead host site written) (X : C.Obj)

abbrev positiveSite := site.positiveBinder selected.code selected.index selected.agrees

/-- The actual positive opening is Cartesian over the original lexical
    chart, retaining precisely the selected native small member. -/
def positiveOpen :
    Iso ((positiveSite selected).input.space X) (Opened selected.kernel.family.projection (site.chart X)) :=
  thenIso (site.selectedIso selected.index X)
    (thenIso (castIso (selected.relativeFamily X).symm) (reindexIso selected.kernel (site.chart X)).symm)

theorem positiveOpen_parameter :
    (positiveOpen selected X).forward.thenMap (oldInput selected.kernel.family.projection (site.chart X)) =
      (site.selectedOld selected.index).map X :=
  (congrArg ((site.selectedIso selected.index X).forward.thenMap _).thenMap
    (reindexIso_read_old selected.kernel (site.chart X))).trans
    ((congrArg (site.selectedIso selected.index X).forward.thenMap
      (castChosen_over (selected.relativeFamily X).symm)).trans (site.selected_original selected.index X))

theorem positiveOpen_argument :
    (positiveOpen selected X).forward.thenMap (actualArgument selected.kernel.family.projection (site.chart X)) =
      (positiveSite selected).chart X := rfl

end Positive

section External

variable (site) (domain : Fibrant.{u+1,u} scope.base) (X : C.Obj)

private abbrev localDomain := domain.reindex scope.parameters
private abbrev externalSite := site.externalBinder domain

private def externalForward :
    Map ((externalSite site domain).input.space X) (Opened (localDomain domain).family.projection (site.chart X)) where
  apply point := ⟨(point.val.1, ((externalSite site domain).chart X).apply point),
    congrArg (fun move => move.apply point) (site.external_chart_old domain X)⟩
  natural point sub := Subtype.ext (Prod.ext rfl (((externalSite site domain).chart X).natural point sub))

private def externalBackward :
    Map (Opened (localDomain domain).family.projection (site.chart X)) ((externalSite site domain).input.space X) where
  apply point := ⟨(point.val.1, (scope.underExternal domain).parameters.apply point.val.2),
    ((domain.family.reindexFamilyMap scope.parameters).over point.val.2).trans
      ((congrArg scope.parameters.apply point.property).trans (congrArg (fun move => move.apply point.val.1) (site.over X)))⟩
  natural point sub := Subtype.ext (Prod.ext rfl ((scope.underExternal domain).parameters.natural point.val.2 sub))

/-- Flatten the two genuine external pullback squares without changing
    the original external argument or the checked opened chart. -/
def externalOpen :
    Iso ((externalSite site domain).input.space X) (Opened (localDomain domain).family.projection (site.chart X)) where
  forward := externalForward site domain X
  backward := externalBackward site domain X
  backward_forward point := Subtype.ext (Prod.ext rfl
    (congrArg (fun move => move.apply point) ((externalSite site domain).over X)))
  forward_backward point := by
    apply Subtype.ext
    refine Prod.ext rfl ?_
    apply (domain.family.reindexLift scope.parameters).ext
    · exact (congrArg (fun move => move.apply ((externalBackward site domain X).apply point))
        (site.external_chart_old domain X)).trans point.property.symm
    · exact congrArg (fun move => move.apply ((externalBackward site domain X).apply point))
        ((externalSite site domain).over X)

theorem externalOpen_parameter :
    (externalOpen site domain X).forward.thenMap (oldInput (localDomain domain).family.projection (site.chart X)) =
      (SignatureNativePrefixExternalBindings.oldInput site.parameter domain).map X := rfl

theorem externalOpen_argument :
    (externalOpen site domain X).forward.thenMap (actualArgument (localDomain domain).family.projection (site.chart X)) =
      (externalSite site domain).chart X := rfl

end External

section Transfer

variable {Γ A S : Context.{u}} (domain : Fibrant.{u+1,u} Γ)
  {chart : Map S Γ} {argument : Map A domain.family.total}
  (opened : Iso A (Opened domain.family.projection chart))
  (reads : opened.forward.thenMap (actualArgument domain.family.projection chart) = argument)
  {body : TypeForm domain.family.total} (sectionValue : Graph body argument)

include reads in
/-- Translate a section over the evaluated opened site to the actual
    literal lexical argument pullback before performing abstraction. -/
def literalBody : Graph body (actualArgument domain.family.projection chart) where
  value := opened.backward.thenMap sectionValue.value
  over := (congrArg opened.backward.thenMap sectionValue.over).trans
    (Map.equal_of_apply_eq fun point =>
      (congrArg (fun move => move.apply (opened.backward.apply point)) reads).symm.trans
        (congrArg (actualArgument domain.family.projection chart).apply (opened.forward_backward point)))

theorem literalBody_reads :
    opened.forward.thenMap (literalBody domain opened reads sectionValue).value = sectionValue.value :=
  Map.equal_of_apply_eq fun point => congrArg sectionValue.value.apply (opened.backward_forward point)

end Transfer

end ActualSites

section Binding

open SignatureLexicalTypeClosure (TypeAt)

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  {scope : Scope.{u}} (site : Site P scope) {formed : TypeForm scope.total}
  (sections : ∀ X, Graph formed (site.chart X))

/-- Interpret the freshly written binder by the chosen graphs, keeping
    the same semantic parameters and the original checked lexical scope. -/
def boundSite : Site P (scope.bind formed) where
  input := site.input
  generated := site.generated
  parameter := site.parameter
  chart X := (sections X).lift
  over X := (congrArg (fun map => map.thenMap scope.parameters) (sections X).lift_over).trans
    (site.over X)

theorem boundSite_old (X : C.Obj) :
    ((boundSite site sections).chart X).thenMap (TypeAt.here formed).atCurrent.projection = site.chart X :=
  (sections X).lift_over

theorem boundSite_fresh (X : C.Obj) :
    ((boundSite site sections).chart X).thenMap (Section.fresh (original := scope) formed).term.name =
      (sections X).value :=
  (sections X).lift_value

variable {host : Host.{u}}

theorem fresh_reads (formation : TypeForm scope.total) :
    RawTerm.elaborate host (scope.bind formation) (.variable 0) =
      some (Section.fresh (original := scope) formation).value :=
  rfl

/-- A checked written head in the original signature goes to precisely
    the scope used by the selected semantic binder. -/
theorem checked_head {written : RawType} {formation : TypeForm scope.total}
    (typing : RawType.Derives host scope written formation)
    (tail : List RawType) :
    SignatureKaposiKovacsSyntax.checkSignature host scope (written :: tail) =
      SignatureKaposiKovacsSyntax.checkSignature host (scope.bind formation) tail := by
  change (RawType.elaborate host scope written).bind _ = _
  rw [(RawType.elaborate_iff host).mpr typing]
  rfl

end Binding

section Checked

open SignatureNativePrefixSourceIdentity (CodeRead)

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  {scope : Scope.{u}} {site : Site P scope} {host : Host.{u}}

section Positive

variable {written : RawTerm} (domain : CodeRead host site written)
  (body : TypeForm (scope.decoded domain.code).total)
  (evaluation : ∀ X, Graph body ((positiveSite domain).chart X))

private abbrev positiveBody (X : C.Obj) :=
  literalBody domain.kernel (positiveOpen domain X) (positiveOpen_argument domain X) (evaluation X)

def positiveGraph (X : C.Obj) : Graph (.inductiveProduct domain.code body) (site.chart X) :=
  positive (site.chart X) domain.code body (positiveBody domain body evaluation X)

/-- Interpret the real declaration after evaluating its body at the
    actually opened positive argument. -/
def bindPositive : Site P (scope.bind (.inductiveProduct domain.code body)) :=
  boundSite site (positiveGraph domain body evaluation)

include domain in
theorem positive_checked {rawBody : RawType}
    (opened : RawType.Derives host (scope.decoded domain.code) rawBody body) :
    RawType.Derives host scope (.positiveProduct written rawBody) (.inductiveProduct domain.code body) :=
  .positiveProduct domain.checked opened

end Positive

section External

variable (site) (domain : Fibrant.{u+1,u} scope.base)
  (body : TypeForm (scope.underExternal domain).total)
  (evaluation : ∀ X, Graph body ((site.externalBinder domain).chart X))

private abbrev externalBody (X : C.Obj) :=
  literalBody (domain.reindex scope.parameters) (externalOpen site domain X)
    (externalOpen_argument site domain X) (evaluation X)

def externalGraph (X : C.Obj) : Graph (.externalProduct (domain.reindex scope.parameters) body) (site.chart X) :=
  external (domain.reindex scope.parameters) body (site.chart X) (externalBody site domain body evaluation X)

/-- Interpret the real declaration, using every generalized external
    argument in its pulled dependent domain. -/
def bindExternal : Site P (scope.bind (.externalProduct (domain.reindex scope.parameters) body)) :=
  boundSite site (externalGraph site domain body evaluation)

theorem external_checked {token : Nat} {rawBody : RawType}
    (lookup : host.external.type scope.base token = some domain)
    (opened : RawType.Derives host (scope.underExternal domain) rawBody body) :
    RawType.Derives host scope (.externalProduct token rawBody) (.externalProduct (domain.reindex scope.parameters) body) :=
  .externalProduct lookup opened

end External
end Checked

section Observation

private theorem apply_name_congr {Γ Δ : Context.{u}} (domain : Fibrant.{u+1,u} Γ)
    (codomain : Formed domain.family.total) {before after : Map Δ Γ}
    {first next : Term Δ (Formed.product domain codomain).total}
    (same : first.name = next.name)
    (left : Over (Formed.product domain codomain).projection before first)
    (right : Over (Formed.product domain codomain).projection after next)
    (argument : Term Δ domain.family.total)
    (oldFit : Over domain.family.projection before argument)
    (newFit : Over domain.family.projection after argument) :
    (SignatureLargeApplication.apply before codomain first left argument oldFit).name =
      (SignatureLargeApplication.apply after codomain next right argument newFit).name := by
  cases codomain <;> apply Map.equal_of_apply_eq <;> intro d point <;>
    exact DependentProduct.evaluate_eq (congrArg (fun move => move.apply point) same) rfl
      ((oldFit point).trans (left point).symm) ((newFit point).trans (right point).symm)

variable {Γ Δ S : Context.{u}} (domain : Fibrant.{u+1,u} Γ)
  (body : TypeForm domain.family.total) (chart : Map S Γ)
  (opened : Graph body (actualArgument domain.family.projection chart))
  (current : Map S Δ) {base : Map Δ Γ}
  (function : Term Δ (Formed.product domain body.formed).total)
  (atFunction : Over (Formed.product domain body.formed).projection base function)
  (argument : Term Δ domain.family.total) (atArgument : Over domain.family.projection base argument)

private theorem observed_apply_beta
    (oldChart : current.thenMap base = chart)
    (freshName : current.thenMap function.name = abstractValue domain body chart opened) :
    current.thenMap (SignatureLargeApplication.apply base body.formed function atFunction argument atArgument).name =
      (openArgument domain.family.projection chart (Map.identityMap S) (current.thenMap argument.name)
        ((Map.equal_of_apply_eq fun point => atArgument (current.apply point)).trans oldChart)).thenMap opened.value := by
  let changedArg := weakenTerm current argument
  have fits : Over domain.family.projection ((Map.identityMap S).thenMap chart) changedArg :=
    fun point => (atArgument (current.apply point)).trans (congrArg (fun move => move.apply point) oldChart)
  have narrowed := apply_name_congr domain body.formed
    (before := current.thenMap base) (after := (Map.identityMap S).thenMap chart)
    (first := weakenTerm current function) (next := Term.named (abstractValue domain body chart opened))
    freshName (fun point => atFunction (current.apply point))
    (fun point => congrArg (fun move => move.apply point) (abstractValue_over domain body chart opened))
    changedArg (fun point => atArgument (current.apply point)) fits
  exact (SignatureLargeApplication.apply_weaken base body.formed function atFunction argument atArgument current).symm.trans
    (narrowed.trans (application_form_beta domain chart body.formed opened.value opened.over
      (Map.identityMap S) changedArg fits))

end Observation

section ActualApplication

open SignatureNativePrefixSourceIdentity (CodeRead)
open SignatureLargeApplication (decodedArgument decodedArgument_at externalArgument externalArgument_at)

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  {scope : Scope.{u}} {site : Site P scope} {host : Host.{u}}

section Positive

variable {written : RawTerm} (domain : CodeRead host site written)
  (body : TypeForm (scope.decoded domain.code).total)
  (evaluation : ∀ X, Graph body ((positiveSite domain).chart X))

private abbrev positiveFormation := TypeForm.inductiveProduct domain.code body
private abbrev freshPositive := Section.fresh (original := scope) (positiveFormation domain body)
private abbrev positiveBinding := bindPositive domain body evaluation

variable (X : C.Obj)
  (argument : Term (scope.bind (positiveFormation domain body)).total domain.kernel.family.total)
  (atArgument : Over domain.kernel.family.projection (freshPositive domain body).parameter argument)

include atArgument in
private theorem positive_fit :
    (((positiveBinding domain body evaluation).chart X).thenMap argument.name).thenMap domain.kernel.family.projection =
      site.chart X :=
  (Map.equal_of_apply_eq fun point => atArgument (((positiveBinding domain body evaluation).chart X).apply point)).trans
    (boundSite_old site (positiveGraph domain body evaluation) X)

/-- Read the native fresh positive call in the evaluated model at its
    actual opened argument, including the codomain's original section. -/
theorem fresh_positive_beta :
    ((positiveBinding domain body evaluation).chart X).thenMap
      (SignatureLargeApplication.apply (freshPositive domain body).parameter body.formed
        (freshPositive domain body).term (freshPositive domain body).over argument atArgument).name =
    ((openArgument domain.kernel.family.projection (site.chart X) (Map.identityMap _)
      (((positiveBinding domain body evaluation).chart X).thenMap argument.name)
      (positive_fit domain body evaluation X argument atArgument)).thenMap (positiveOpen domain X).backward).thenMap
        (evaluation X).value :=
  observed_apply_beta domain.kernel body (site.chart X) (positiveBody domain body evaluation X)
    ((positiveBinding domain body evaluation).chart X) (freshPositive domain body).term
    (freshPositive domain body).over argument atArgument
    (boundSite_old site (positiveGraph domain body evaluation) X)
    (boundSite_fresh site (positiveGraph domain body evaluation) X)

/-- Replay a written positive application of slot zero after its
    actual operand and member conversion have succeeded. -/
theorem fresh_positive_replays {source : RawTerm}
    {read : Value (scope.bind (positiveFormation domain body)).total}
    {argCode : Map (scope.bind (positiveFormation domain body)).total russellUniverse.{u}}
    {argMember : SignatureSurface.MemberAt argCode}
    {selected : SignatureSurface.MemberAt ((freshPositive domain body).parameter.thenMap domain.code.name)}
    (argumentRead : RawTerm.elaborate host (scope.bind (positiveFormation domain body)) source = some read)
    (argValue : read.eraseCore = some (.member argCode argMember))
    (conversion : host.identity.member argMember = some selected) :
    RawTerm.elaborate host (scope.bind (positiveFormation domain body)) (.positiveApply (.variable 0) source) =
      some (Value.applyAt (freshPositive domain body).parameter body (freshPositive domain body).term
        (freshPositive domain body).over (decodedArgument (freshPositive domain body).parameter domain.code selected)
        (decodedArgument_at (freshPositive domain body).parameter domain.code selected)) := by
  apply (RawTerm.positive_apply_iff host _ _ _ _).mpr
  refine ⟨_, read, fresh_reads _, argumentRead, ?_⟩
  exact (Value.positiveApply_product_iff host.identity (freshPositive domain body).parameter domain.code body
    (freshPositive domain body).term (freshPositive domain body).over read _).mpr
    ⟨argCode, argMember, selected, argValue, conversion, rfl⟩

end Positive

section External

variable (site) (domain : Fibrant.{u+1,u} scope.base)
  (body : TypeForm (scope.underExternal domain).total)
  (evaluation : ∀ X, Graph body ((site.externalBinder domain).chart X))

private abbrev pulledExternal := domain.reindex scope.parameters
private abbrev externalFormation := TypeForm.externalProduct (pulledExternal domain) body
private abbrev freshExternal := Section.fresh (original := scope) (externalFormation domain body)
private abbrev externalBinding := bindExternal site domain body evaluation

variable (X : C.Obj)
  (argument : Term (scope.bind (externalFormation domain body)).total (pulledExternal domain).family.total)
  (atArgument : Over (pulledExternal domain).family.projection (freshExternal domain body).parameter argument)

include atArgument in
private theorem external_fit :
    (((externalBinding site domain body evaluation).chart X).thenMap argument.name).thenMap (pulledExternal domain).family.projection =
      site.chart X :=
  (Map.equal_of_apply_eq fun point => atArgument (((externalBinding site domain body evaluation).chart X).apply point)).trans
    (boundSite_old site (externalGraph site domain body evaluation) X)

/-- Read the native fresh external call in the evaluated model, with the
    precise dependent codomain at the original external argument. -/
theorem fresh_external_beta :
    ((externalBinding site domain body evaluation).chart X).thenMap
      (SignatureLargeApplication.apply (freshExternal domain body).parameter body.formed
        (freshExternal domain body).term (freshExternal domain body).over argument atArgument).name =
    ((openArgument (pulledExternal domain).family.projection (site.chart X) (Map.identityMap _)
      (((externalBinding site domain body evaluation).chart X).thenMap argument.name)
      (external_fit site domain body evaluation X argument atArgument)).thenMap (externalOpen site domain X).backward).thenMap
        (evaluation X).value :=
  observed_apply_beta (pulledExternal domain) body (site.chart X) (externalBody site domain body evaluation X)
    ((externalBinding site domain body evaluation).chart X) (freshExternal domain body).term
    (freshExternal domain body).over argument atArgument
    (boundSite_old site (externalGraph site domain body evaluation) X)
    (boundSite_fresh site (externalGraph site domain body evaluation) X)

/-- Replay the written external application of slot zero after the
    actual token lookup and its literal reindexed-domain comparison. -/
theorem fresh_external_replays {token : Nat}
    {externalDomain : Fibrant.{u+1,u} scope.base}
    {supplied : SignatureExternalProducts.Argument externalDomain}
    (lookup : host.external.term scope.base token = some ⟨externalDomain, supplied⟩)
    (same : externalDomain.reindex (scope.bind (externalFormation domain body)).parameters =
      (pulledExternal domain).reindex (freshExternal domain body).parameter) :
    let selected : SignatureExternalProducts.Argument ((pulledExternal domain).reindex (freshExternal domain body).parameter) :=
      same ▸ SignatureKaposiKovacsSyntax.ExternalTheory.pullArgument
        (scope.bind (externalFormation domain body)).parameters supplied
    RawTerm.elaborate host (scope.bind (externalFormation domain body)) (.externalApply (.variable 0) token) =
      some (Value.applyAt (freshExternal domain body).parameter body (freshExternal domain body).term
        (freshExternal domain body).over (externalArgument (freshExternal domain body).parameter (pulledExternal domain) selected)
        (externalArgument_at (freshExternal domain body).parameter (pulledExternal domain) selected)) := by
  dsimp only
  rw [RawTerm.elaborate, fresh_reads (externalFormation domain body)]
  exact (Host.largeApply_iff host (scope.bind (externalFormation domain body))
    (freshExternal domain body).parameter (pulledExternal domain) body (freshExternal domain body).term
    (freshExternal domain body).over token _).mpr ⟨externalDomain, supplied, same, lookup, rfl⟩

end External

end ActualApplication

end
end NatCubical.Glue.Sections.SignatureNativePrefixProductBinderSections
