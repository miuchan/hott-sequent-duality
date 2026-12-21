import CubicalSignatureExternalBranchGuardTransport
import CubicalSignatureCheckedOperationModels

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.BodyReassociation.ScopedAlignment

open DeclarativeRaw.Named (Names)
open Signature ConstructorCharts

universe m

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token Old New OldLabel NewLabel : Type m}
  {old : Table SortLabel VarLabel Token Old OldLabel} {new : Table SortLabel VarLabel Token New NewLabel}
  {sorts : Names SortLabel J.Obj} {oldHeader : Table.Checked sorts old} {newHeader : Table.Checked sorts new}
  {addresses : Addresses old new} {alignment : CheckedAlignment addresses oldHeader newHeader}
  (move : ScopedAlignment alignment)

private theorem cast_law_equation {sig : Signature J} (presented : Presentation sig)
    {first next : J.Obj} (same : first = next) {d} (law : presented.Law first d) :
    HEq (presented.equation (cast (congrArg (fun i => presented.Law i d) same) law)) (presented.equation law) := by
  cases same
  rfl

private theorem cast_law_moved_equation {source target : Signature J} (move : CheckedOperationTransport source target)
    (presented : Presentation source) {first next : J.Obj} (same : first = next) {d} (law : presented.Law first d) :
    HEq (move.equation (presented.equation (cast (congrArg (fun i => presented.Law i d) same) law)))
      (move.equation (presented.equation law)) := by
  cases same
  rfl

/-- The presentation of each successful adaptive check has the same
dependent domains and indexed laws in the transported branch syntax. -/
theorem adaptive_presentation_alignment {source : DeclarativeRaw.Named.Source VarLabel oldHeader.names}
    (original : source.Scoped) (checked : AdaptiveGuards.Scoped.Conditions original.directShape C) :
    let before := (AdaptiveGuards.Scoped.certify original.directShape checked).lower
    let after := (AdaptiveGuards.Scoped.certify (move.transportScope original).directShape
      (move.adaptive_conditions original checked)).lower
    CheckedOperationTransport.PresentationAlignment move.forward before after := by
  let before := (AdaptiveGuards.Scoped.certify original.directShape checked).lower
  let transported := move.adaptive_conditions original checked
  let after := (AdaptiveGuards.Scoped.certify (move.transportScope original).directShape transported).lower
  change CheckedOperationTransport.PresentationAlignment move.forward before after
  refine ⟨move.scoped_domain_on_forward original, ?_, ?_⟩
  · intro i d law
    cases law with
    | index name =>
      exact ⟨.index name, move.scoped_index_equation original ⟨i, d, name⟩⟩
    | endpoint name upper =>
      let same := congrArg Head.sort (move.forward.head_eq (original.cells name).op.val)
      let target := Presentation.Law.endpoint (written := after) name upper
      refine ⟨cast (congrArg (fun i => after.Law i (source.dimension name)) same) target, ?_⟩
      exact eq_of_heq ((cast_law_equation after same target).trans
        (move.scoped_cell_endpoint_equation original name upper (checked.2.2.1 name) (transported.2.2.1 name)))
  · intro i d law
    cases law with
    | index name =>
      exact ⟨.index name, move.scoped_index_equation original ⟨i, d, name⟩⟩
    | endpoint name upper =>
      let same := congrArg Head.sort (move.forward.head_eq (original.cells name).op.val)
      let source := Presentation.Law.endpoint (written := before) name upper
      refine ⟨cast (congrArg (fun i => before.Law i (before.dimension name)) same.symm) source, ?_⟩
      exact eq_of_heq ((move.scoped_cell_endpoint_equation original name upper (checked.2.2.1 name) (transported.2.2.1 name)).trans
        (cast_law_moved_equation move.forward before same.symm source).symm)

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.BodyReassociation.ScopedAlignment
