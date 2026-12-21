import CubicalSignatureBasedJReplay

namespace NatCubical.Glue.Sections.SignatureBasedJReplay.KernelResult

open SignatureIdentityCompiler (Context Binder MotiveJudgement Arguments Expr)
open SignatureSurface (Synthesized SectionAt Term)

universe u

variable {Γ : Context.{u}} {binder : Binder Γ} {motive : MotiveJudgement binder}
  (original : KernelResult motive)

/-- Insert compiled premises at the exact names already checked by the
    original kernel. The endpoint and whole proof retain their simultaneous
    substitution, and the motive and method can use other typed programs. -/
def withPrograms (body : Expr motive.code) (method : Expr motive.method)
    (endpoint : Expr original.arguments.endpoint) (proof : Expr original.arguments.identity) : KernelResult motive :=
  ⟨original.arguments, .eliminate motive original.arguments body method endpoint proof⟩

theorem withPrograms_is_cut (body : Expr motive.code) (method : Expr motive.method)
    (endpoint : Expr original.arguments.endpoint) (proof : Expr original.arguments.identity) :
    ∃ head : Map binder.scope motive.family.family.total,
      (withPrograms original body method endpoint proof).expression.compile.code = .cut (.read head) proof.compile.code :=
  ⟨_, rfl⟩

private theorem name_agrees (arguments : Arguments binder)
    (first next : Expr (motive.elimination arguments)) :
    Expr.execute_eliminate_section motive arguments first = Expr.execute_eliminate_section motive arguments next := by
  let lhs : KernelResult motive := ⟨arguments, first⟩
  let rhs : KernelResult motive := ⟨arguments, next⟩
  have executes : first.compile.code.execute = next.compile.code.execute :=
    first.compile.exactName.trans next.compile.exactName.symm
  apply Map.equal_of_apply_eq
  intro d point
  apply (motive.family.family.reindexLift arguments.identity).ext
  · exact (lhs.sectionAt.atParameter point).trans (rhs.sectionAt.atParameter point).symm
  · exact (lhs.section_projects point).trans
      ((congrArg (fun map => map.apply point) executes).trans (rhs.section_projects point).symm)

private theorem named_sections_equal {family : Fibrant.{u+1,u} Γ}
    {lhs rhs : Map Γ family.family.total} (same : lhs = rhs)
    (lhsOver : ∀ {d} (point : Γ.At d), (lhs.apply point).1 = point)
    (rhsOver : ∀ {d} (point : Γ.At d), (rhs.apply point).1 = point) :
    (⟨Term.named lhs, lhsOver⟩ : SectionAt family) = ⟨Term.named rhs, rhsOver⟩ := by
  cases same
  rfl

/-- Changing the programs for the independently checked premises
    preserves the complete native result in its exact substituted family. -/
theorem withPrograms_output (body : Expr motive.code) (method : Expr motive.method)
    (endpoint : Expr original.arguments.endpoint) (proof : Expr original.arguments.identity) :
    (withPrograms original body method endpoint proof).output = original.output := by
  let next := withPrograms original body method endpoint proof
  have sectionEqual : next.sectionAt = original.sectionAt :=
    named_sections_equal (name_agrees original.arguments next.expression original.expression)
      next.sectionAt.atParameter original.sectionAt.atParameter
  exact congrArg (fun member : SectionAt (motive.family.reindex original.arguments.identity) =>
    Synthesized.member (motive.atArguments original.arguments.identity)
      (cast (congrArg SectionAt (Expr.result_type motive original.arguments)) member)) sectionEqual

end NatCubical.Glue.Sections.SignatureBasedJReplay.KernelResult
