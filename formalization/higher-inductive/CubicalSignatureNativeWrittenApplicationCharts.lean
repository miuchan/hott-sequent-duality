import CubicalSignatureNativeRawValueReads
import CubicalSignatureNativeWrittenBinderCharts

namespace NatCubical.Glue.Sections.SignatureNativeWrittenApplicationCharts

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Scope Host RawTerm)
open SignatureKaposiKovacsDeclarativeApplications (PositiveCut ExternalCut)
open SignatureLexicalTypeClosure (Value)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixExpressions (Shape Morphism)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixCheckedEndpointBoundaries (ValueRead CutChart)
open SignatureNativePrefixTermExpressions (Substitution)
open SignatureNativePrefixRawArityMonos (Comparison constantArity variableArity compatible)
open SignatureNativePrefixRecursiveCellTower (Object Endofunctor)
open SignatureNativePrefixRecursiveFixedGuards (Parameter)
open SignatureNativeRawBoundaryExpressions (identity thenMap compatibleRight)
open SignatureNativeRawSubstitutionExpressions (pair comparison_ext)
open SignatureNativeRawValueReads (seed Realization SubstitutionRead)
open SignatureNativeWrittenBinderCharts (SiteChart fixedOver readProfile fixedDomain externalArity externalChart
  resultComparison nativeCarrierChart positiveChart positiveChart_member)
open SignatureExternalProducts (Argument)

universe u

noncomputable section

section RawExternal

variable {A K : Context.{u}} {F : Endofunctor A} (parameter : Parameter F K)
  {domain : Fibrant.{u+1,u} K} (argument : Argument domain)

private def suppliedSlot : Comparison F (constantArity (fixedOver A domain.family.total)) where
  value X := ⟨⟨fun point => ((F.obj X).project.apply point, argument.term.name.apply ((parameter.map X).apply point)),
    fun point restriction => Prod.ext ((F.obj X).project.natural point restriction)
      (((parameter.map X).thenMap argument.term.name).natural point restriction)⟩, rfl⟩
  natural {X _} move := Subtype.ext (Map.equal_of_apply_eq fun point => Prod.ext
    (congrArg (fun map => map.apply point) (F.map move).property).symm
    (congrArg (fun map : Map (F.obj X).total K => argument.term.name.apply (map.apply point)) (parameter.natural move)).symm)

private theorem suppliedSlot_over :
    thenMap (identity F) (readProfile parameter) = thenMap (suppliedSlot parameter argument) (fixedDomain domain.family.projection) := by
  apply comparison_ext
  intro X
  exact Subtype.ext (Map.equal_of_apply_eq fun point => Prod.ext rfl (argument.over ((parameter.map X).apply point)).symm)

/-- The actual external argument determines a natural cut into the
    opened raw input. The common result and external index are forced. -/
def externalCut : Comparison F (externalArity parameter domain.family.projection) :=
  pair (readProfile parameter) (fixedDomain domain.family.projection) (identity F) (suppliedSlot parameter argument)
    (suppliedSlot_over parameter argument)

end RawExternal

variable {B : Context.{u}} {P : Prefix B} {D : Shape P.paths} {entry : Endpoint D}
  {scope : Scope.{u}} {site : Site P.paths scope} {result : Morphism site.input D} (X : P.models.Obj)
  (prior : SiteChart site result (seed (entry := entry) X))

/-- The raw external cut is exactly the checked lexical substitution at
    the original seed. The two projected reads are the original input
    and the actual host-supplied external argument. -/
def external {domain : Fibrant.{u+1,u} scope.base} (argument : Argument domain) :
    SubstitutionRead (entry := entry) X (Substitution.external site argument) prior.comparison.cells.forward
      (externalChart prior domain).comparison.cells.forward where
  expression := externalCut prior.parameter argument
  square := by
    apply Map.equal_of_apply_eq
    intro d point
    have priorInput := congrArg (fun map => prior.comparison.cells.forward.apply (map.apply point))
      (Substitution.externalArgument_prior site argument X)
    have parameter := congrArg (fun map => argument.term.name.apply (map.apply point)) prior.profile
    have selected : ((Substitution.external site argument).arity.map X |>.apply point).val.2 =
        argument.term.name.apply ((site.parameter.map X).apply point) :=
      congrArg (fun map => map.apply point) (Substitution.externalArgument_value site argument X)
    exact Subtype.ext (Prod.ext priorInput.symm
      (Prod.ext (congrArg (prior.arity.obj (seed (entry := entry) X)).project.apply priorInput.symm)
        (parameter.trans selected.symm)))

variable {host : Host.{u}} {motion : Motions entry} {function bodySource : RawTerm} {fn outcome : Value scope.total}

/-- Compile the original checked external application from its actual
    argument and recursively compiled opened body. -/
def externalApply {token : Nat} {domain : Fibrant.{u+1,u} scope.base} (argument : Argument domain)
    (selected : host.external.term scope.base token = some ⟨domain, argument⟩)
    (body : ValueRead motion host (site.externalBinder domain) bodySource)
    (functionRead : RawTerm.elaborate host scope function = some fn) (cut : ExternalCut host scope fn token outcome)
    (checked : CutChart (Substitution.external site argument) body outcome)
    (bodyRaw : Realization X body (externalChart prior domain).comparison.cells.forward) :
    Realization X (SignatureNativePrefixCheckedEndpointBoundaries.externalApply argument selected body functionRead cut checked)
      prior.comparison.cells.forward :=
  SubstitutionRead.read X (external X prior argument) bodyRaw checked
    (by rw [RawTerm.elaborate, functionRead]; exact ExternalCut.exact.mp cut)

section Positive

open SignatureNativePrefixExpressions (indices)
open SignatureNativePrefixSourceIdentity (CodeRead)
open SignatureNativePrefixTermExpressions (Member)
open SignatureNativePrefixDisplayPresentation (native)
open SignatureSurface (MemberAt)

variable {host : Host.{u}} {domain argument : RawTerm}

private abbrev display (P : Prefix B) := native P.paths

/-- A native member reads the same lexical value in the active prefix's
    chosen small result family, including its whole motion. -/
def nativeRead (member : Member host site argument) : ValueRead (display P).motions host site argument where
  lexical := member.lexical
  checked := member.checked
  code := member.code
  member := member.member
  erased := member.erased
  native := member.native.thenMap (display P).pack
  observes := member.reads

variable (read : CodeRead host site domain)
  (chart : SiteChart site read.index (seed (entry := (display P).endpoint) X))

/-- The new variable is read by the second raw compatible projection.
    Its native reading and its lexical slot are derived by the checker. -/
def fresh : Realization X (nativeRead (Member.fresh read))
    (positiveChart read chart (nativeCarrierChart (P := P.paths) (X := X))).comparison.cells.forward where
  expression := compatibleRight (resultComparison chart.arity) (resultComparison (variableArity _))
  agrees := positiveChart_member read chart (nativeCarrierChart (P := P.paths) (X := X))

private def positiveCut (argument : Comparison chart.arity (variableArity ((indices P.paths).space X))) :
    Comparison chart.arity (compatible (resultComparison chart.arity) (resultComparison (variableArity _))) :=
  pair (resultComparison chart.arity) (resultComparison (variableArity _)) (identity chart.arity) argument
    (comparison_ext fun Y => Subtype.ext (argument.value Y).property.symm)

variable (member : Member host site argument) {chosen : MemberAt read.code.name}
  (selected : host.atMember read.code member.lexical = some chosen)
  (atIndex : ∀ Y, member.index.map Y = read.index.map Y)
  (rawArgument : Realization X (nativeRead member) chart.comparison.cells.forward)

/-- The checked positive cut retains the entire recursively read member
    together with the original input, in the literal compatible arity. -/
def positive : SubstitutionRead (entry := (display P).endpoint) X (Substitution.positive read member selected atIndex)
    chart.comparison.cells.forward
    (positiveChart read chart (nativeCarrierChart (P := P.paths) (X := X))).comparison.cells.forward where
  expression := positiveCut X read chart rawArgument.expression
  square := by
    apply Map.equal_of_apply_eq
    intro d point
    have prior := congrArg (fun map : Map (site.input.space X) (site.input.space X) =>
      chart.comparison.cells.forward.apply (map.apply point)) (Substitution.positiveArgument_prior read member atIndex X)
    have checked := congrArg (fun map => ((display P).read X).backward.apply (map.apply point))
      (Substitution.positiveArgument_member read member atIndex X)
    exact Subtype.ext (Prod.ext prior.symm
      ((congrArg (fun map => map.apply point) rawArgument.agrees).trans checked.symm))

/-- Compile the original checked positive application by pairing its
    recursively compiled argument and reusing the compiled body. -/
def positiveApply
    (body : ValueRead (display P).motions host (site.positiveBinder read.code read.index read.agrees) bodySource)
    (functionRead : RawTerm.elaborate host scope function = some fn) (cut : PositiveCut host.identity fn member.lexical outcome)
    (checked : CutChart (Substitution.positive read member selected atIndex) body outcome)
    (bodyRaw : Realization X body (positiveChart read chart (nativeCarrierChart (P := P.paths) (X := X))).comparison.cells.forward) :
    Realization X (SignatureNativePrefixCheckedEndpointBoundaries.positive read member selected atIndex body functionRead cut checked)
      chart.comparison.cells.forward :=
  SubstitutionRead.read X (positive X read chart member selected atIndex rawArgument) bodyRaw checked
    ((RawTerm.positive_apply_iff host scope function argument outcome).mpr
      ⟨fn, member.lexical, functionRead, member.checked, PositiveCut.exact.mp cut⟩)

end Positive

end
end NatCubical.Glue.Sections.SignatureNativeWrittenApplicationCharts
