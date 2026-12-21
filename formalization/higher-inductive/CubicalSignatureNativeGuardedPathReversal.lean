import CubicalSignatureNativeGuardedPathSquares

namespace NatCubical.Glue.Sections.SignatureNativeGuardedPathReversal

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions projection)
open SignatureNativePrefixEndpointPathNames (Naming)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixGuardedEndpoints (Rule Model Arrow category pathModel pathLeft pathRight pathValue_full)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Inverse)
open BrownMappingPaths (paths applyPaths)

universe u

noncomputable section

def reversePath (U : Presheaf.{u}) : Map (paths U) (paths U) where
  apply {d} path := U.restrict path (reverseLineSub d)
  natural path sub := restrict_reverseLine_lift U path sub

theorem reversePath_map {U V : Presheaf.{u}} (move : Map U V) :
    (reversePath U).thenMap (applyPaths move) = (applyPaths move).thenMap (reversePath V) :=
  Map.equal_of_apply_eq fun path => (move.natural path _).symm

variable {B : Context.{u}} {old : Prefix B} {D : Shape old.paths} {entry : Endpoint D} {motion : Motions entry}
  {rule : Rule entry motion} (X : Model rule)

private abbrev reflexive := old.models.id X.old
private abbrev path := old.paths (reflexive X)
private abbrev move := Arrow.id X

/-- A reversal is an actual earlier model involution, with the
    two literal path evaluations and the two arity motions reversed. -/
structure Reversal where
  flip : old.models.Hom (path X).apex (path X).apex
  involutive : old.models.thenDo flip flip = old.models.id (path X).apex
  left : old.models.thenDo flip (path X).left = (path X).right
  input : (rule.input.change flip).thenMap (rule.input.motion (reflexive X)) =
    (rule.input.motion (reflexive X)).thenMap (reversePath (rule.input.space X.old))
  result : (entry.change flip).value.thenMap (motion.value (reflexive X)) =
    (motion.value (reflexive X)).thenMap (reversePath (entry.family X.old).family.total)

namespace Reversal

variable {X} (reversal : Reversal X) (names : Naming entry motion)

private abbrev first := (pathModel names (move X)).value.thenMap (entry.change reversal.flip).value
private abbrev next := (rule.input.change reversal.flip).thenMap (pathModel names (move X)).value

private theorem readIndex : (first reversal names).thenMap (entry.family (path X).apex).family.projection =
    (next reversal names).thenMap (entry.family (path X).apex).family.projection :=
  (congrArg (pathModel names (move X)).value.thenMap ((projection entry motion).natural reversal.flip).symm).trans
    ((congrArg (fun map => map.thenMap (D.change reversal.flip)) (pathModel names (move X)).over).trans
      ((rule.result.natural reversal.flip).trans
        (congrArg (rule.input.change reversal.flip).thenMap (pathModel names (move X)).over).symm))

private theorem readLeft : (first reversal names).thenMap (entry.change (path X).left).value =
    (next reversal names).thenMap (entry.change (path X).left).value := by
  have output := (entry.map_comp reversal.flip (path X).left).symm.trans
    (congrArg (fun oldMap => (entry.change oldMap).value) reversal.left)
  have input := (rule.input.change_comp reversal.flip (path X).left).symm.trans
    (congrArg (fun oldMap => rule.input.change oldMap) reversal.left)
  exact (congrArg (pathModel names (move X)).value.thenMap output).trans
    ((pathRight names (move X)).preserves.trans
      ((congrArg (fun map => map.thenMap X.value) input.symm).trans
        (congrArg (rule.input.change reversal.flip).thenMap (pathLeft names (move X)).preserves).symm))

private theorem readFull : (first reversal names).thenMap (motion.value (reflexive X)) =
    (next reversal names).thenMap (motion.value (reflexive X)) :=
  (congrArg (pathModel names (move X)).value.thenMap reversal.result).trans
    ((congrArg (fun map => map.thenMap (reversePath (entry.family X.old).family.total))
      (pathValue_full names (move X))).trans
        ((congrArg (rule.input.motion (reflexive X)).thenMap (reversePath_map X.value).symm).trans
          ((congrArg (fun map => map.thenMap (applyPaths X.value)) reversal.input.symm).trans
            (congrArg (rule.input.change reversal.flip).thenMap (pathValue_full names (move X))).symm)))

/-- Reversal preserves the actual installed field on the whole path
    by its original base, cap, and complete trajectory readings. -/
def lift : Arrow (pathModel names (move X)) (pathModel names (move X)) where
  old := reversal.flip
  preserves := Map.equal_of_apply_eq fun point => names.ext _
    (congrArg (fun map => map.apply point) (readIndex reversal names))
    (congrArg (fun map => map.apply point) (readLeft reversal names))
    (congrArg (fun map => map.apply point) (readFull reversal names))

def liftInverse : Inverse (E := category rule) (lift reversal names) :=
  ⟨lift reversal names, Arrow.ext reversal.involutive, Arrow.ext reversal.involutive⟩

theorem lift_left : (lift reversal names).thenMap (pathLeft names (move X)) = pathRight names (move X) :=
  Arrow.ext reversal.left

include reversal in
/-- The actual upper identity-path evaluation inherits the original
    mark from the lower evaluation and the chosen reversal. -/
theorem upper_marked : old.Marked (pathRight names (move X)).old := by
  change old.Marked (path X).right
  rw [← reversal.left]
  exact old.composeMarked (old.isoMarked (f := reversal.flip)
    ⟨reversal.flip, reversal.involutive, reversal.involutive⟩) (old.leftMarked (reflexive X))

end Reversal

end
end NatCubical.Glue.Sections.SignatureNativeGuardedPathReversal
