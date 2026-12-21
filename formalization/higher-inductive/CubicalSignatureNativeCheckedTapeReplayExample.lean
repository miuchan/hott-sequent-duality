import CubicalSignatureNativeCheckedTapeBoundaryReplay
import CubicalSignatureNativeCheckedPointedLoop

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTapeReplayExample

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeCheckedPointedLoop (AdmitsPoint installed finish telescope)
open SignatureNativeCheckedTapeBoundaryReplay (Replay replay replay_index)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {scope : Scope.{u}} (site : Site P.paths scope)
  (host : Host.{u}) (accepted : AdmitsPoint site host)

/-- Use the actual checked universe, point and loop, with the lexical
    scope and model category computed by each installed declaration. -/
def checkedReplay : Replay site (finish site host accepted) := replay (telescope site host accepted)

theorem old_address (slot : Nat) : (checkedReplay site host accepted).move.rename.index slot = slot + 3 :=
  replay_index (telescope site host accepted) slot

theorem old_model (X : (installed site host accepted).models.Obj) :
    (checkedReplay site host accepted).restriction.functor.obj X = X.old.old.old := rfl

theorem old_arrow {X Y : (installed site host accepted).models.Obj} (f : (installed site host accepted).models.Hom X Y) :
    (checkedReplay site host accepted).restriction.functor.map f = f.old.old.old := rfl

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTapeReplayExample
