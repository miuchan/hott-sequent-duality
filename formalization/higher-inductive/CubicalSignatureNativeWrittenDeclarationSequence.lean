import CubicalSignatureNativeWrittenOpeningSubstitution

namespace NatCubical.Glue.Sections.SignatureNativeWrittenDeclarationSequence

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm RawType RawSignature checkSignature)
open SignatureKaposiKovacsExternalParameterReplay (ScopeChange)
open SignatureKaposiKovacsRecursiveSignatureReplay (underDeclaration CodeReplay type_rechecks)
open SignatureKaposiKovacsExternalKernelReplay (Kernel)
open SignatureKaposiKovacsRawRenaming (type signature finalAddresses)
open SignatureLexicalTypeClosure (TypeForm TypeAt)
open SignatureFormationRecheck (FormationChart)
open SignatureDeclaredVariableReplay (hereMap hereLift bindMap boundTerm_along)
open SignatureKaposiKovacsLargeGuardedFields (Graph)
open SignatureKaposiKovacsDisplayedUniverse (liftMap)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixProductBinderSections (boundSite)
open SignatureNativeWrittenBoundarySubstitution (SiteChange WrittenAlong recheckWritten)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixCheckedEndpointBoundaries (Target)
open SignatureNativePrefixResolutionDescent (Guard)
open SignatureNativeCompiledBoundaryComparison (Presentation)
open SignatureMemberConversionReplay (ConversionReplay)
open SignatureKaposiKovacsRecursiveTermReplay (ApplicationReads)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B}

section CartesianGraphs

variable {old next : Scope.{u}} {move : ScopeChange old next}
  {firstSite : Site P.paths old} {nextSite : Site P.paths next} (sites : SiteChange move firstSite nextSite)
  {first : TypeForm old.total} {shifted : TypeForm next.total} (formed : FormationChart move.rename.change first shifted)
  (graphs : ∀ X, Graph first (firstSite.chart X))

private abbrev incoming (X : P.models.Obj) := (sites.arity.map X).thenMap (graphs X).value

private theorem incoming_over (X : P.models.Obj) :
    (incoming sites graphs X).thenMap first.formed.projection = (nextSite.chart X).thenMap move.rename.change :=
  (congrArg (sites.arity.map X).thenMap (graphs X).over).trans (sites.lexical X).symm

/-- Transport the actual graph of the selected declaration by its
    Cartesian formation square. No target graph is supplied. -/
def movedGraph (X : P.models.Obj) : Graph shifted (nextSite.chart X) where
  value := liftMap formed.cartesian.lift (nextSite.chart X) (incoming sites graphs X)
    (fun point => congrArg (fun map => map.apply point) (incoming_over sites graphs X))
  over := Map.equal_of_apply_eq fun _ => formed.cartesian.lift.lift_parameter _ _ _

theorem graph_reads (X : P.models.Obj) :
    (movedGraph sites formed graphs X).value.thenMap formed.cartesian.map.value = incoming sites graphs X :=
  Map.equal_of_apply_eq fun _ => formed.cartesian.lift.lift_value _ _ _

/-- An actual bound declaration opens its target site by lifting the
    original named graph, retaining both the fresh and inherited locals. -/
def boundSiteChange : SiteChange (underDeclaration move first shifted formed)
    (boundSite firstSite graphs) (boundSite nextSite (movedGraph sites formed graphs)) where
  arity := sites.arity
  parameter := sites.parameter
  lexical X := by
    let moved := movedGraph sites formed graphs X
    let native := bindMap first shifted move.rename.change formed.cartesian.map
    apply Map.equal_of_apply_eq
    intro d point
    apply (hereLift first).ext
    · exact (native.over (moved.lift.apply point)).trans
        ((congrArg move.rename.change.apply (congrArg (fun map => map.apply point) moved.lift_over)).trans
          ((congrArg (fun map => map.apply point) (sites.lexical X)).trans
            (congrArg (fun map => map.apply ((sites.arity.map X).apply point)) (graphs X).lift_over).symm))
    · have fresh := congrArg (fun map => map.apply (moved.lift.apply point))
        (boundTerm_along first shifted move.rename.change formed.cartesian.map)
      have read := congrArg formed.cartesian.map.value.apply (congrArg (fun map => map.apply point) moved.lift_value)
      have original := congrArg (fun map => map.apply ((sites.arity.map X).apply point)) (graphs X).lift_value
      exact fresh.trans (read.trans ((congrArg (fun map => map.apply point) (graph_reads sites formed graphs X)).trans original.symm))

end CartesianGraphs

set_option genSizeOf false in
/-- A checked declaration list over one native model prefix names each
    new lexical binder by an actual section graph at the reached site. -/
inductive Checked (host : Host.{u}) (P : Prefix B) :
    ∀ {old last : Scope.{u}}, Site P.paths old → RawSignature → Site P.paths last → Type (u+3) where
  | empty {scope : Scope.{u}} (site : Site P.paths scope) : Checked host P site [] site
  | extend {old last : Scope.{u}} {site : Site P.paths old} {finish : Site P.paths last}
      {head : RawType} {tail : RawSignature} {formed : TypeForm old.total}
      (checked : RawType.elaborate host old head = some formed)
      (graphs : ∀ X, Graph formed (site.chart X)) :
      Checked host P (boundSite site graphs) tail finish → Checked host P site (head :: tail) finish

namespace Checked

variable {host : Host.{u}} {old last : Scope.{u}} {firstSite : Site P.paths old} {lastSite : Site P.paths last}
    {written : RawSignature} (source : Checked host P firstSite written lastSite)

include source in
theorem checks : checkSignature host old written = some last := by
  induction source with
  | empty _ => rfl
  | extend known _ _ ih => exact Option.bind_eq_some_iff.mpr ⟨_, known, ih⟩

end Checked

variable {source target : Host.{u}}

structure Transported {old next last : Scope.{u}} {firstSite : Site P.paths old} {nextSite : Site P.paths next}
    {lastSite : Site P.paths last} {written : RawSignature}
    (original : Checked source P firstSite written lastSite) {move : ScopeChange old next}
    (sites : SiteChange move firstSite nextSite)
    (Admits : ∀ {next old : Context.{u}}, Map next old → Prop) where
  finish : Scope.{u}
  finalSite : Site P.paths finish
  checked : Checked target P nextSite (signature move.rename.index written) finalSite
  terminalMove : ScopeChange last finish
  terminalSites : SiteChange terminalMove lastSite finalSite
  terminalAdmitted : Admits terminalMove.base
  addresses : terminalMove.rename.index = finalAddresses move.rename.index written

variable {Admits : ∀ {next old : Context.{u}}, Map next old → Prop}
  (kernel : Kernel source target Admits) (codes : CodeReplay source target Admits)

include kernel codes in
/-- Recheck a whole finite declaration sequence and construct its
    target interpreted lexical sites, from the original checked
    graphs and the admitted initial substitution. -/
theorem recheckSequence {old last : Scope.{u}} {firstSite : Site P.paths old} {lastSite : Site P.paths last}
    {written : RawSignature} (original : Checked source P firstSite written lastSite) :
    ∀ {next : Scope.{u}} {nextSite : Site P.paths next} {move : ScopeChange old next}
      (sites : SiteChange move firstSite nextSite), Admits move.base →
      Nonempty (Transported (target := target) original sites Admits) := by
  induction original with
  | empty start =>
    intro next nextSite move sites admitted
    exact ⟨⟨next, nextSite, .empty nextSite, move, sites, admitted, rfl⟩⟩
  | @extend current last start finish head tail first checked graphs rest ih =>
    intro next nextSite move sites admitted
    obtain ⟨shifted, known, ⟨chart⟩⟩ := type_rechecks kernel codes head move admitted checked
    let nextSites := boundSiteChange sites chart graphs
    obtain ⟨replayed⟩ := ih nextSites admitted
    exact ⟨⟨replayed.finish, replayed.finalSite, .extend known (movedGraph sites chart graphs) replayed.checked,
      replayed.terminalMove, replayed.terminalSites, replayed.terminalAdmitted, replayed.addresses⟩⟩

namespace Transported

variable {old next last : Scope.{u}} {firstSite : Site P.paths old} {nextSite : Site P.paths next}
    {lastSite : Site P.paths last} {written : RawSignature}
    {original : Checked source P firstSite written lastSite} {move : ScopeChange old next}
    {sites : SiteChange move firstSite nextSite} (moved : Transported (target := target) original sites Admits)

/-- The checked target list returns exactly the terminal scope of the
    transported declarations in the public native signature checker. -/
theorem target_checks : checkSignature target next (signature move.rename.index written) = some moved.finish :=
  moved.checked.checks

variable {D : Shape P.paths} {entry : Endpoint D} {motion : Motions entry}
    {writtenResult : RawTerm} {result : Target entry source lastSite writtenResult}
    {full : Guard last.base} {I : Type v} (boundary : Presentation (motion := motion) result full I)

/-- The actual terminal SiteChange rechecks the boundary at its
    retained lexical addresses after all the declarations. -/
def recheckBoundary (external : Kernel source target Admits) (converts : ConversionReplay source.identity target.identity)
    (applications : ApplicationReads source target Admits) : WrittenAlong (target := target) moved.terminalSites boundary :=
  recheckWritten moved.terminalSites boundary external converts applications moved.terminalAdmitted

end Transported

end
end NatCubical.Glue.Sections.SignatureNativeWrittenDeclarationSequence
