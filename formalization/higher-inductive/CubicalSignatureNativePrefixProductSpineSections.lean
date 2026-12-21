import CubicalSignatureNativePrefixProductBinderSections
import CubicalSignatureNativeMixedRecipeCompiler

namespace NatCubical.Glue.Sections.SignatureNativePrefixProductSpineSections

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term)
open SignatureLexicalTypeClosure (TypeForm)
open SignatureKaposiKovacsSyntax (Host Scope RawType RawTerm)
open SignatureKaposiKovacsLargeGuardedFields (Graph)
open SignatureKaposiKovacsDisplayedProductRecursion (Recipe)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativeMixedRecipeCompiler (Opening Positive)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixProductBinderSections (Opened oldInput actualArgument openArgument
  positiveOpen positiveOpen_argument positiveOpen_parameter externalOpen externalOpen_argument externalOpen_parameter
  literalBody literalBody_reads positive external positive_beta external_beta)
open SignatureNativePrefixExternalBindings (reindexIso reindexIso_read_old)
open SignatureNativePrefixSourceIdentity
  (CodeRead Endpoint sourceType binder ends typed decoded_agrees)
open SignatureNativePrefixIdentityDisplays (literalIso reads_projection)
open SignatureNativePrefixExpressions (Morphism)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CubicalMaps (Iso)

universe u

noncomputable section

section Iso

private def thenIso {A T R : Context.{u}} (first : Iso A T) (next : Iso T R) : Iso A R where
  forward := first.forward.thenMap next.forward
  backward := next.backward.thenMap first.backward
  backward_forward point := (congrArg first.backward.apply (next.backward_forward (first.forward.apply point))).trans
    (first.backward_forward point)
  forward_backward point := (congrArg next.forward.apply (first.forward_backward (next.backward.apply point))).trans
    (next.forward_backward point)

private def retag {A : Context.{u}} {first next : Fibrant.{u+1,u} A} (same : first = next) :
    Map first.family.total next.family.total :=
  same ▸ Map.identityMap _

private def retagIso {A : Context.{u}} {first next : Fibrant.{u+1,u} A} (same : first = next) :
    Iso first.family.total next.family.total :=
  ⟨retag same, retag same.symm, by intro d value; cases same; rfl, by intro d value; cases same; rfl⟩

private theorem retag_over {A : Context.{u}} {first next : Fibrant.{u+1,u} A} (same : first = next) :
    (retag same).thenMap next.family.projection = first.family.projection := by
  cases same
  rfl

end Iso

section Open

variable {B : Context.{u}} {P : Prefix B} {scope : Scope.{u}} {host : Host.{u}} {site : Site P.paths scope}

section Relative

variable {written first last : RawTerm} (code : CodeRead host site written)
  (a : Endpoint code first) (b : Endpoint code last) (X : P.models.Obj)

private abbrev original := Russell.decodeFibrant (sourceType code a b).name
private abbrev native := literalIso X code.index (ends code a b) (typed code a b X)

private def relativeOpen :
    Iso ((binder code a b).input.space X) (Opened (original code a b).family.projection (site.chart X)) :=
  thenIso (native code a b X) (thenIso (retagIso (decoded_agrees code a b X).symm)
    (reindexIso (original code a b) (site.chart X)).symm)

private theorem relativeOpen_parameter :
    (relativeOpen code a b X).forward.thenMap (oldInput (original code a b).family.projection (site.chart X)) =
      (SignatureNativePrefixSourceIdentity.prior code a b).map X :=
  (congrArg ((native code a b X).forward.thenMap (retag (decoded_agrees code a b X).symm)).thenMap
    (reindexIso_read_old (original code a b) (site.chart X))).trans
    ((congrArg (native code a b X).forward.thenMap (retag_over (decoded_agrees code a b X).symm)).trans
      (reads_projection X code.index (ends code a b) (typed code a b X)))

private theorem relativeOpen_argument :
    (relativeOpen code a b X).forward.thenMap (actualArgument (original code a b).family.projection (site.chart X)) =
      (binder code a b).chart X := rfl

end Relative

variable {written : RawTerm} {code : Term scope.total russellUniverse.{u}}
  (select : Positive host site written code) (X : P.models.Obj)

/-- A selected positive opening is the actual lexical Cartesian argument
    display, including when its values are complete member-identity lines. -/
def positiveOpening :
    Iso (select.opened.input.space X) (Opened (Russell.decodeFibrant code.name).family.projection (site.chart X)) :=
  match select with
  | .fibre read => positiveOpen read X
  | .relative read a b => relativeOpen read a b X

theorem positiveOpening_parameter :
    (positiveOpening select X).forward.thenMap
      (oldInput (Russell.decodeFibrant code.name).family.projection (site.chart X)) = select.prior.map X :=
  match select with
  | .fibre read => positiveOpen_parameter read X
  | .relative read a b => relativeOpen_parameter read a b X

theorem positiveOpening_argument :
    (positiveOpening select X).forward.thenMap
      (actualArgument (Russell.decodeFibrant code.name).family.projection (site.chart X)) = select.opened.chart X :=
  match select with
  | .fibre read => positiveOpen_argument read X
  | .relative read a b => relativeOpen_argument read a b X

end Open

section Evaluation

open SignatureLargeFormations (Formed)

variable {Γ A S : Context.{u}} (domain : Fibrant.{u+1,u} Γ) {chart : Map S Γ}
  (body : TypeForm domain.family.total)
  (prior : Map A S) (arg : Map A domain.family.total)
  (fits : arg.thenMap domain.family.projection = prior.thenMap chart)

include fits in
/-- Evaluate the actual large product on the lexical argument supplied
    by the opened chart, retaining the dependent result projection. -/
def evaluateGraph (fn : Map S (Formed.product domain body.formed).total)
    (fnOver : fn.thenMap (Formed.product domain body.formed).projection = chart) : Graph body arg :=
  let function := Term.named (prior.thenMap fn)
  let atFunction : SignatureLargeApplication.Over (Formed.product domain body.formed).projection (prior.thenMap chart) function :=
    fun point => congrArg (fun (move : Map S Γ) => move.apply (prior.apply point)) fnOver
  let atArgument : SignatureLargeApplication.Over domain.family.projection (prior.thenMap chart) (Term.named arg) :=
    fun point => congrArg (fun (move : Map A Γ) => move.apply point) fits
  ⟨(SignatureLargeApplication.apply (prior.thenMap chart) body.formed function atFunction (Term.named arg) atArgument).name,
    Map.equal_of_apply_eq (SignatureLargeApplication.apply_at (prior.thenMap chart) body.formed
      function atFunction (Term.named arg) atArgument)⟩

variable (opened : Iso A (Opened domain.family.projection chart))
  (readsPrior : opened.forward.thenMap (oldInput domain.family.projection chart) = prior)
  (readsArgument : opened.forward.thenMap (actualArgument domain.family.projection chart) = arg)

include readsPrior readsArgument in
private theorem argument_chart :
    openArgument domain.family.projection chart prior arg fits = opened.forward := by
  apply Map.equal_of_apply_eq
  intro d point
  apply Subtype.ext
  exact Prod.ext (congrArg (fun map => map.apply point) readsPrior).symm
    (congrArg (fun map => map.apply point) readsArgument).symm

end Evaluation

section Steps

variable {B : Context.{u}} {P : Prefix B} {scope : Scope.{u}} {host : Host.{u}} {site : Site P.paths scope}
  {written : RawTerm} {code : Term scope.total russellUniverse.{u}}

section Positive

variable (chosen : Positive host site written code) (body : TypeForm (scope.decoded code).total) (X : P.models.Obj)

def curryPositive (inner : Graph body (chosen.opened.chart X)) :
    Graph (.inductiveProduct code body) (site.chart X) :=
  positive (site.chart X) code body
    (literalBody (Russell.decodeFibrant code.name) (positiveOpening chosen X) (positiveOpening_argument chosen X) inner)

def openPositive (fn : Graph (.inductiveProduct code body) (site.chart X)) :
    Graph body (chosen.opened.chart X) :=
  evaluateGraph (Russell.decodeFibrant code.name) body (chosen.prior.map X) (chosen.opened.chart X)
    (chosen.chart_prior X) fn.value fn.over

theorem openPositive_curry (inner : Graph body (chosen.opened.chart X)) :
    openPositive chosen body X (curryPositive chosen body X inner) = inner := by
  let kernel := Russell.decodeFibrant code.name
  let literal := literalBody kernel (positiveOpening chosen X) (positiveOpening_argument chosen X) inner
  let argument := Term.named (chosen.opened.chart X)
  let fits : SignatureLargeApplication.Over kernel.family.projection ((chosen.prior.map X).thenMap (site.chart X)) argument :=
    fun point => congrArg (fun map => map.apply point) (chosen.chart_prior X)
  apply Graph.ext
  exact (positive_beta (site.chart X) code body literal (chosen.prior.map X) argument fits).trans
    ((congrArg (fun map => map.thenMap literal.value)
      (argument_chart kernel (chosen.prior.map X) (chosen.opened.chart X) (Map.equal_of_apply_eq fits) (positiveOpening chosen X)
        (positiveOpening_parameter chosen X) (positiveOpening_argument chosen X))).trans
      (literalBody_reads kernel (positiveOpening chosen X) (positiveOpening_argument chosen X) inner))

end Positive

section External

variable (site) (domain : Fibrant.{u+1,u} scope.base)
  (body : TypeForm (scope.underExternal domain).total) (X : P.models.Obj)

private abbrev externalDomain := domain.reindex scope.parameters
private abbrev oldExternal := (SignatureNativePrefixExternalBindings.oldInput site.parameter domain).map X

def curryExternal (inner : Graph body ((site.externalBinder domain).chart X)) :
    Graph (.externalProduct (externalDomain domain) body) (site.chart X) :=
  external (externalDomain domain) body (site.chart X)
    (literalBody (externalDomain domain) (externalOpen site domain X) (externalOpen_argument site domain X) inner)

def openExternal (fn : Graph (.externalProduct (externalDomain domain) body) (site.chart X)) :
    Graph body ((site.externalBinder domain).chart X) :=
  evaluateGraph (externalDomain domain) body (oldExternal site domain X) ((site.externalBinder domain).chart X)
    (site.external_chart_old domain X) fn.value fn.over

theorem openExternal_curry (inner : Graph body ((site.externalBinder domain).chart X)) :
    openExternal site domain body X (curryExternal site domain body X inner) = inner := by
  let kernel := externalDomain domain
  let literal := literalBody kernel (externalOpen site domain X) (externalOpen_argument site domain X) inner
  let argument := Term.named ((site.externalBinder domain).chart X)
  let fits : SignatureLargeApplication.Over kernel.family.projection
      ((oldExternal site domain X).thenMap (site.chart X)) argument :=
    fun point => congrArg (fun map => map.apply point) (site.external_chart_old domain X)
  apply Graph.ext
  exact (external_beta kernel body (site.chart X) literal (oldExternal site domain X) argument fits).trans
    ((congrArg (fun map => map.thenMap literal.value)
      (argument_chart kernel (oldExternal site domain X) ((site.externalBinder domain).chart X) (Map.equal_of_apply_eq fits)
        (externalOpen site domain X) (externalOpen_parameter site domain X) (externalOpen_argument site domain X))).trans
      (literalBody_reads kernel (externalOpen site domain X) (externalOpen_argument site domain X) inner))

end External
end Steps

section Spine

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}}

variable {scope : Scope.{u}} {written : RawType} {formed : TypeForm scope.total}
  {recipe : Recipe host scope written formed} {site : Site P.paths scope}
  {lastScope : Scope.{u}} {terminal : RawType} {lastForm : TypeForm lastScope.total}
  {last : Recipe host lastScope terminal lastForm} {atLast : Site P.paths lastScope}

variable (steps : Opening host P recipe site last atLast) (X : P.models.Obj)

/-- Abstract only the checked binders in the original recipe address.
    The base case is the supplied terminal graph at the reached scope. -/
def curryGraph : Graph lastForm (atLast.chart X) → Graph formed (site.chart X) := by
  induction steps with
  | done _ _ => exact id
  | positive _ _ turn _ deeper =>
    exact fun terminal => curryPositive turn _ X (deeper terminal)
  | external site _ _ _ deeper =>
    exact fun terminal => curryExternal site _ _ X (deeper terminal)

/-- Evaluate the selected function down the very same checked opening,
    applying each native product to its actual parameter. -/
def applyGraph : Graph formed (site.chart X) → Graph lastForm (atLast.chart X) := by
  induction steps with
  | done _ _ => exact id
  | positive _ _ turn _ deeper =>
    exact fun graph => deeper (openPositive turn _ X graph)
  | external site _ _ _ deeper =>
    exact fun graph => deeper (openExternal site _ _ X graph)

/-- Reading the original binder tape of the curried declaration
    recovers the entire chosen terminal graph. -/
theorem apply_curry (value : Graph lastForm (atLast.chart X)) :
    applyGraph steps X (curryGraph steps X value) = value := by
  induction steps with
  | done _ _ => rfl
  | positive _ _ turn inner ih =>
    exact (congrArg (applyGraph inner X) (openPositive_curry turn _ X (curryGraph inner X value))).trans (ih value)
  | external site _ _ inner ih =>
    exact (congrArg (applyGraph inner X) (openExternal_curry site _ _ X (curryGraph inner X value))).trans (ih value)

theorem depth_with_terminal :
    steps.depth + Opening.binderCount terminal = Opening.binderCount written := by
  induction steps with
  | done _ _ => exact Nat.zero_add _
  | positive _ _ _ inner ih =>
    exact (Nat.add_right_comm inner.depth 1 _).trans (congrArg (· + 1) ih)
  | external _ _ _ inner ih =>
    exact (Nat.add_right_comm inner.depth 1 _).trans (congrArg (· + 1) ih)

end Spine

end
end NatCubical.Glue.Sections.SignatureNativePrefixProductSpineSections
