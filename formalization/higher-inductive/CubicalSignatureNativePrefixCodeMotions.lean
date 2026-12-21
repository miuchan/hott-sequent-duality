import CubicalSignatureNativePrefixCodeDerivation
import CubicalSignatureNativePrefixEndpointMotionSubstitution

namespace NatCubical.Glue.Sections.SignatureNativePrefixCodeDerivation

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Scope Host RawTerm)
open SignatureKaposiKovacsDisplayedLocalCodes (ScopeWeakening)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixInfinitaryCodeSemantics (Meaning)
open SignatureNativePrefixTermExpressions (Substitution)
open SignatureNativePrefixEndpointTotals (Motions ofExact)
open SignatureNativePrefixEndpointMotionSubstitution (reindexMotions)
open SignatureNativePrefixCodeMeaningSubstitution
  (freshSite freshUniverse freshUniverse_paths retainUniverse retainUniverse_endpoint shiftVariable shiftVariable_endpoint)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}

/-- The newly introduced universe has the actual path of its chosen
    display in the extended native model. -/
def freshMotions (host : Host.{u}) (site : Site P.paths scope) :
    Motions (freshUniverse host site).endpoint :=
  ofExact _ (freshUniverse_paths host site)

/-- Extending by another universe retains the earlier motion through
    the actual map forgetting the newly chosen display. -/
def retainedMotions {slot : Nat} (older : Meaning host site (.variable slot)) (motion : Motions older.endpoint) :
    Motions (retainUniverse older).endpoint :=
  (retainUniverse_endpoint older).symm ▸
    ⟨fun f => motion.value f.old, fun f => motion.projects f.old,
      fun f => motion.lower f.old, fun f => motion.upper f.old, fun f => motion.graph f.old⟩

/-- An actual retained lexical offset transports the entire previous path. -/
def shiftedMotions {target : Scope.{u}} {prior : Site P.paths target} {slot : Nat}
    (sub : Substitution site prior) (source : Meaning host prior (.variable slot))
    (weakens : ScopeWeakening target scope) (agrees : weakens.map = sub.lexical)
    (motion : Motions source.endpoint) :
    Motions (shiftVariable sub slot source weakens agrees).endpoint :=
  (shiftVariable_endpoint sub slot source weakens agrees).symm ▸
    reindexMotions source.endpoint sub.arity motion

namespace PositiveStep

variable {function argument source : RawTerm} (step : PositiveStep host site function argument source)
  (body : Meaning host step.binder source)

/-- The checked positive application inherits the generic body's whole
    trajectory along its actual selected argument substitution. -/
def motions (motion : Motions body.endpoint) : Motions (step.interpret body).endpoint :=
  ((step.body body).apply_endpoint step.operand step.picked step.index).symm ▸
    reindexMotions body.endpoint step.substitution.arity motion

end PositiveStep

namespace CodeDerivation.PositiveChain

variable {written : RawTerm} {tree : CodeDerivation host site written}
  {target : Scope.{u}} {there : Site P.paths target} {source : RawTerm}
  {leaf : CodeDerivation host there source} {sub : Substitution site there}

/-- Any finite chain of actual positive cuts transports the trajectory
    of its interpreted leaf, without an exact path evaluation premise. -/
def motions (chain : PositiveChain P tree leaf sub) (motion : Motions leaf.evaluate.endpoint) :
    Motions tree.evaluate.endpoint := by
  induction chain with
  | stop _ => exact motion
  | step step _ ih => exact step.motions _ (ih motion)

end CodeDerivation.PositiveChain

end
end NatCubical.Glue.Sections.SignatureNativePrefixCodeDerivation
