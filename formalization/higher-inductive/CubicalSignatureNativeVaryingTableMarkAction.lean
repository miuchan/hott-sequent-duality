import CubicalSignatureNativeVaryingSignedMarkedPullback
import CubicalSignatureNativeMarkedLineTableReindexing
import CubicalSignatureNativeVerticalPathReplacementMark

namespace NatCubical.Glue.Sections.SignatureNativeVaryingTableMarkAction

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint Model Arrow category)
open SignatureNativeCodeLineFixedFibre (read readMove fixedEnds install installMove installMove_marked_iff)
open SignatureNativeFixedCodeLineTransport (Move)
open SignatureNativeCodeLineTableMatching (matching)
open SignatureNativeMarkedLineTableReindexing (object projection factor factor_commutes factor_unique)
open SignatureNativeMixedCodeLineExtension (Marked)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {S : Shape P.paths} {ends : Bool → Endpoint S}
  {old : P.models.Obj} {V W : Model ends} (v : Arrow V W) (earlier : P.models.Hom old V.old)
  (oldFills : ∀ side, UniformFillers (over := matching ((ends side).change earlier)) Cofibrations.original)
  (newFills : ∀ side, UniformFillers
    (over := matching ((ends side).change (P.models.thenDo earlier v.native.old))) Cofibrations.original)

private abbrev composite := P.models.thenDo earlier v.native.old
private abbrev source := object V earlier oldFills
private abbrev target := object W (composite v earlier) newFills
private abbrev left := projection V earlier oldFills
private abbrev right := projection W (composite v earlier) newFills

/-- The actual signed-table action across a square with identity
source, computed by the original strict Cartesian factor. -/
def action : Arrow (source earlier oldFills) (target v earlier newFills) :=
  factor W (composite v earlier) newFills ((left earlier oldFills).thenMap v) (P.models.id old)
    (P.models.id_then _).symm

theorem action_reads : (action v earlier oldFills newFills).thenMap (right v earlier newFills) =
    (left earlier oldFills).thenMap v :=
  factor_commutes _ _ _ _ _ _

private abbrev fixedAction : Move (fixedEnds ends old) (read ends (source earlier oldFills)) (read ends (target v earlier newFills)) :=
  readMove ⟨action v earlier oldFills newFills, rfl⟩

private theorem agrees_at_id {old : P.models.Obj} {X Y : Model ends} (u : P.models.Hom old Y.old)
    (fills : ∀ side, UniformFillers (over := matching ((ends side).change u)) Cofibrations.original)
    {first next : Arrow X (object Y u fills)} (sameOld : X.old = old)
    (firstBase : HEq first.native.old (P.models.id old)) (nextBase : HEq next.native.old (P.models.id old))
    (agrees : first.thenMap (projection Y u fills) = next.thenMap (projection Y u fills)) : first = next := by
  cases sameOld
  have fits : (next.thenMap (projection Y u fills)).native.old = P.models.thenDo (P.models.id X.old) u :=
    congrArg (fun f => P.models.thenDo f u) (eq_of_heq nextBase)
  exact (factor_unique Y u fills _ _ fits first (eq_of_heq firstBase) agrees).trans
    (factor_unique Y u fills _ _ fits next (eq_of_heq nextBase) rfl).symm

variable (witness : UniformFillers (over := matching v.native.value) Cofibrations.original)

open SignatureNativeVaryingSignedMarkedPullback (sourceLine first first_fill second square lift lift_first lift_second)

private abbrev pull :=
  sourceLine v earlier (read ends (target v earlier newFills)) (right v earlier newFills) rfl witness

private abbrev pullFirst :=
  first v earlier (read ends (target v earlier newFills)) (right v earlier newFills) rfl witness

private abbrev pullSecond :=
  second v earlier (read ends (target v earlier newFills)) (right v earlier newFills) rfl witness

private def name : Move (fixedEnds ends old) (read ends (source earlier oldFills)) (pull v earlier newFills witness) :=
  lift v earlier (read ends (target v earlier newFills)) (right v earlier newFills) rfl witness
    (fixedAction v earlier oldFills newFills) (left earlier oldFills) rfl (action_reads v earlier oldFills newFills)

private abbrev recoverNative : Arrow (install ends old (pull v earlier newFills witness)) (source earlier oldFills) :=
  factor V earlier oldFills (pullSecond v earlier newFills witness) (P.models.id old) (P.models.id_then _).symm

private abbrev recover : Move (fixedEnds ends old) (pull v earlier newFills witness) (read ends (source earlier oldFills)) :=
  readMove ⟨recoverNative v earlier oldFills newFills witness, rfl⟩

private theorem name_first :
    (name v earlier oldFills newFills witness).whole.thenFamily (pullFirst v earlier newFills witness).whole =
      (fixedAction v earlier oldFills newFills).whole :=
  lift_first v earlier (read ends (target v earlier newFills)) (right v earlier newFills) rfl witness
    (fixedAction v earlier oldFills newFills) (left earlier oldFills) rfl (action_reads v earlier oldFills newFills)

private theorem name_second :
    (installMove (name v earlier oldFills newFills witness)).val.thenMap (pullSecond v earlier newFills witness) =
      left earlier oldFills :=
  lift_second v earlier (read ends (target v earlier newFills)) (right v earlier newFills) rfl witness
    (fixedAction v earlier oldFills newFills) (left earlier oldFills) rfl (action_reads v earlier oldFills newFills)

private theorem recover_projection :
    (recoverNative v earlier oldFills newFills witness).thenMap (left earlier oldFills) =
      pullSecond v earlier newFills witness :=
  factor_commutes _ _ _ _ _ _

private theorem recover_first :
    (recoverNative v earlier oldFills newFills witness).thenMap (action v earlier oldFills newFills) =
      (installMove (pullFirst v earlier newFills witness)).val := by
  apply agrees_at_id (composite v earlier) newFills
    (first := (recoverNative v earlier oldFills newFills witness).thenMap (action v earlier oldFills newFills))
    (next := (installMove (pullFirst v earlier newFills witness)).val) rfl
    (heq_of_eq (P.models.id_then _)) HEq.rfl
  let C := category ends
  let r := recoverNative v earlier oldFills newFills witness
  let f := action v earlier oldFills newFills
  let a := left earlier oldFills
  let b := right v earlier newFills
  exact (C.assoc r f b).trans
    ((congrArg (fun arrow : Arrow (source earlier oldFills) W => r.thenMap arrow)
      (action_reads v earlier oldFills newFills)).trans
      ((C.assoc r a v).symm.trans
        ((congrArg (fun m => m.thenMap v) (recover_projection v earlier oldFills newFills witness)).trans
          (square v earlier (read ends (target v earlier newFills)) b rfl witness).symm)))

private theorem name_recover :
    (installMove (name v earlier oldFills newFills witness)).val.thenMap (recoverNative v earlier oldFills newFills witness) =
      Arrow.id (source earlier oldFills) := by
  apply agrees_at_id earlier oldFills
    (first := (installMove (name v earlier oldFills newFills witness)).val.thenMap (recoverNative v earlier oldFills newFills witness))
    (next := Arrow.id (source earlier oldFills)) rfl (heq_of_eq (P.models.id_then _)) HEq.rfl
  let C := category ends
  let n := (installMove (name v earlier oldFills newFills witness)).val
  let r := recoverNative v earlier oldFills newFills witness
  let a := left earlier oldFills
  exact (C.assoc n r a).trans
    ((congrArg (fun arrow : Arrow (install ends old (pull v earlier newFills witness)) V => n.thenMap arrow)
      (recover_projection v earlier oldFills newFills witness)).trans
      ((name_second v earlier oldFills newFills witness).trans (C.id_then a).symm))

/-- The signed-table action over a genuinely moving marked receiving
line is uniform when its source prefix is held fixed. The compared
map is the actual Cartesian factor from its original construction. -/
def actionUniform : UniformFillers (over := (action v earlier oldFills newFills).native.value.value)
    Cofibrations.original :=
  UniformFillers.retract (larger := (pullFirst v earlier newFills witness).whole.value) {
    intoDomain := (name v earlier oldFills newFills witness).whole.value
    backDomain := (recover v earlier oldFills newFills witness).whole.value
    intoBase := Map.identityMap _
    backBase := Map.identityMap _
    intoSquare p := congrArg (fun a => a.value.apply p) (name_first v earlier oldFills newFills witness)
    backSquare p := congrArg (fun a => a.native.value.value.apply p) (recover_first v earlier oldFills newFills witness)
    domainCancel p := congrArg (fun a => a.native.value.value.apply p) (name_recover v earlier oldFills newFills witness)
    baseCancel _ := rfl }
    (first_fill v earlier (read ends (target v earlier newFills)) (right v earlier newFills) rfl witness)

theorem actionMarked (marked : Marked P ends v) : Marked P ends (action v earlier oldFills newFills) :=
  SignatureNativeVerticalPathReplacementMark.vertical_marked _ rfl HEq.rfl
    (actionUniform v earlier oldFills newFills (Classical.choice marked.2))

section Compare

variable {new : P.models.Hom old W.old} (newFits : new = composite v earlier)
  (newWitness : ∀ side, UniformFillers (over := matching ((ends side).change new)) Cofibrations.original)
  (compared : Arrow (source earlier oldFills) (object W new newWitness))
  (comparison_old : compared.native.old = P.models.id old)
  (triangle : compared.thenMap (projection W new newWitness) = (left earlier oldFills).thenMap v)

include newFits comparison_old triangle in
theorem comparedMarked (marked : Marked P ends v) : Marked P ends compared := by
  subst new
  have same : compared = action v earlier oldFills newWitness :=
    factor_unique _ _ _ _ _ _ compared comparison_old triangle
  exact same.symm ▸ actionMarked v earlier oldFills newWitness marked

end Compare

end
end NatCubical.Glue.Sections.SignatureNativeVaryingTableMarkAction
