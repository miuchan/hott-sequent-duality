import CubicalSignatureSymbolicClosures
import CubicalSignatureGuardSubstitution

namespace NatCubical.Glue.Sections.SignatureSymbolicClosures

open PrincipalMatching PrincipalMatching.DecodedConstructors
open PrincipalMatching.DecodedConstructors.ProfileCompiler
open AdaptiveGuards (Writer GuardedSubstitution)
open DeclarativeRaw.Named (Names)
open SignatureIntrinsicBoundaries (Symbolic)

universe m

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token Root RootLabel : Type m}
  {table : Table SortLabel VarLabel Token Root RootLabel} {sorts : Names SortLabel J.Obj}
  {header : Table.Checked sorts table} {domains : Signature.Domains header.signature}
  {a b : Arity J} {before : Signature.Context header.signature a} {after : Signature.Context header.signature b}
  {sourceNames : Names VarLabel a.scope.Variable} {targetNames : Names VarLabel b.scope.Variable}
  (entry : Assignment header targetNames a.scope)

/-- Opening a symbolic closure preserves its guard licenses using the
    actual captured arguments and the transported written premises. -/
theorem cut_licensed {i d} (body : Symbolic header sourceNames i d)
    (sourceRead : body.code.Licensed domains C (Writer before))
    (captures : ∀ slot, (entry slot).code.Licensed domains C (Writer after))
    (premises : ∀ guard : before.Guard,
      Writer after ((before.test C guard).substitutePositive (fun slot => (entry slot).code.lower C))) :
    (cut header sourceNames targetNames entry body).code.Licensed domains C (Writer after) :=
  (⟨entry.code, captures, premises⟩ : GuardedSubstitution domains before after).licenses_cut sourceRead

/-- When an actual capture turns each original guard into a declared
    target guard, the target guard positions generate all required proofs. -/
theorem cut_licensed_of_written {i d} (body : Symbolic header sourceNames i d)
    (sourceRead : body.code.Licensed domains C (Writer before))
    (captures : ∀ slot, (entry slot).code.Licensed domains C (Writer after))
    (premises : ∀ guard : before.Guard, ∃ target : after.Guard,
      after.test C target = (before.test C guard).substitutePositive (fun slot => (entry slot).code.lower C)) :
    (cut header sourceNames targetNames entry body).code.Licensed domains C (Writer after) :=
  (GuardedSubstitution.ofWritten (domains := domains) entry.code captures premises).licenses_cut sourceRead

end NatCubical.Glue.Sections.SignatureSymbolicClosures
