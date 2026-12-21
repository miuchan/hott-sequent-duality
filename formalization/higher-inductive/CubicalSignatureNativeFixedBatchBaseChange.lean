import CubicalSignatureNativeFixedCompiledBatches
import CubicalSignatureNativePrefixCellAttachmentBaseChange

namespace NatCubical.Glue.Sections.SignatureNativeFixedBatchBaseChange

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixRecursiveCellTower (Object Move)
open SignatureNativeFixedCompiledCells (FixedRule Seeded boundary)
open SignatureNativeFixedCompiledBatches (sum inject joint free seedLeg cellLeg)
open SignatureNativePrefixLoopPairLifting (Mono)
open SignatureNativePrefixCellAttachment (pushout seed cell descend glue)
open SignatureNativePrefixCellAttachmentBaseChange (pullMap guardPull boundaryPull moved movedOver)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CubicalMaps (Iso)

universe u

noncomputable section

variable {A N : Context.{u}} (base : Map N A)

def pullObject (X : Object A) : Object N :=
  ⟨X.project.pullback base, X.project.pullbackProjection base⟩

def pullMove {X Y : Object A} (f : Move X Y) : Move (pullObject base X) (pullObject base Y) :=
  ⟨pullMap base X.project Y.project f.val f.property, rfl⟩

theorem pullMove_mono {X Y : Object A} (f : Move X Y) (mono : Mono f.val) :
    Mono (pullMove base f).val := by
  intro d first next same
  have coordinates := congrArg Subtype.val same
  have parameter : first.val.1 = next.val.1 :=
    congrArg (fun point : N.At d × Y.total.At d => point.1) coordinates
  have image : f.val.apply first.val.2 = f.val.apply next.val.2 :=
    congrArg (fun point : N.At d × Y.total.At d => point.2) coordinates
  exact Subtype.ext (Prod.ext parameter (mono d image))

theorem pullMove_comp {X Y Z : Object A} (f : Move X Y) (g : Move Y Z) :
    pullMove base (f.thenDo g) = (pullMove base f).thenDo (pullMove base g) := rfl

variable {I : Type (u+1)}

/-- The parameter and the cell label are both retained by the literal
    comparison between pulling a sum and summing the pulled objects. -/
def splitSum (parts : I → Object A) :
    Iso (pullObject base (sum parts)).total (sum fun i => pullObject base (parts i)).total where
  forward := ⟨fun point => ⟨point.val.2.1, ⟨(point.val.1, point.val.2.2), point.property⟩⟩, fun _ _ => rfl⟩
  backward := ⟨fun point => ⟨(point.2.val.1, ⟨point.1, point.2.val.2⟩), point.2.property⟩, fun _ _ => rfl⟩
  backward_forward _ := rfl
  forward_backward _ := rfl

theorem splitSum_label (parts : I → Object A) (i : I) :
    (pullMove base (inject parts i)).val.thenMap (splitSum base parts).forward =
      (inject (fun j => pullObject base (parts j)) i).val := rfl

theorem splitSum_over (parts : I → Object A) :
    (splitSum base parts).forward.thenMap (sum fun i => pullObject base (parts i)).project =
      (pullObject base (sum parts)).project := rfl

variable {S : Object A}

def pullSeed (X : Seeded S) : Seeded (pullObject base S) :=
  ⟨pullObject base X.carrier, pullMove base X.seed⟩

/-- Pull the original guard and its boundary into the pulled seed.
    The result is still fixed and the guard is still monic. -/
def pullRule (rule : FixedRule S) : FixedRule (pullObject base S) where
  input := pullObject base rule.input
  guard := pullObject base rule.guard
  includeGuard := pullMove base rule.includeGuard
  originalBoundary := pullMove base rule.originalBoundary
  mono := pullMove_mono base rule.includeGuard rule.mono

section Comparison

variable (rules : I → FixedRule S) (X : Seeded S)

private abbrev pulled := fun i => pullRule base (rules i)
private abbrev pulledBase := pullSeed base X
private abbrev oldInclude := (joint rules).includeGuard.val
private abbrev oldBoundary := (boundary (joint rules) X).val
private abbrev newInclude := (joint (pulled base rules)).includeGuard.val
private abbrev newBoundary := (boundary (joint (pulled base rules)) (pulledBase base X)).val

private theorem oldFits :
    (oldBoundary rules X).thenMap X.carrier.project = (oldInclude rules).thenMap (joint rules).input.project :=
  (boundary (joint rules) X).property.trans (joint rules).includeGuard.property.symm

private abbrev pulledInclude :=
  guardPull (oldInclude rules) (oldBoundary rules X) X.carrier.project (joint rules).input.project (oldFits rules X) base

private abbrev pulledBoundary := boundaryPull (oldBoundary rules X) X.carrier.project base

private abbrev inputIso := splitSum base (fun i => (rules i).input)

private def guardInto :
    Map (joint (pulled base rules)).guard.total (((oldBoundary rules X).thenMap X.carrier.project).pullback base) where
  apply point :=
    let previous := (splitSum base (fun i => (rules i).guard)).backward.apply point
    ⟨previous.val, (congrArg (fun map => map.apply previous.val.2) (boundary (joint rules) X).property).trans previous.property⟩
  natural _ _ := Subtype.ext rfl

private def guardOut :
    Map (((oldBoundary rules X).thenMap X.carrier.project).pullback base) (joint (pulled base rules)).guard.total where
  apply point := (splitSum base (fun i => (rules i).guard)).forward.apply
    ⟨point.val, (congrArg (fun map => map.apply point.val.2) (boundary (joint rules) X).property).symm.trans point.property⟩
  natural _ _ := rfl

private theorem guardInto_include :
    (guardInto base rules X).thenMap (pulledInclude base rules X) =
      (newInclude base rules).thenMap (inputIso base rules).backward :=
  Map.equal_of_apply_eq fun _ => Subtype.ext rfl

private theorem guardOut_include :
    (guardOut base rules X).thenMap (newInclude base rules) =
      (pulledInclude base rules X).thenMap (inputIso base rules).forward :=
  Map.equal_of_apply_eq fun _ => rfl

private theorem guardInto_boundary :
    (guardInto base rules X).thenMap (pulledBoundary base rules X) = newBoundary base rules X :=
  Map.equal_of_apply_eq fun _ => Subtype.ext rfl

private theorem guardOut_boundary :
    (guardOut base rules X).thenMap (newBoundary base rules X) = pulledBoundary base rules X :=
  Map.equal_of_apply_eq fun _ => Subtype.ext rfl

private abbrev middle := moved (oldInclude rules) (oldBoundary rules X) X.carrier.project
  (joint rules).input.project (oldFits rules X) base

private def toMiddle : Map (free (pulled base rules) (pulledBase base X)).old.carrier.total (middle base rules X) :=
  descend (newInclude base rules) (newBoundary base rules X)
    (seed (pulledInclude base rules X) (pulledBoundary base rules X))
    ((inputIso base rules).backward.thenMap (cell (pulledInclude base rules X) (pulledBoundary base rules X)))
    ((congrArg (fun map => map.thenMap (seed (pulledInclude base rules X) (pulledBoundary base rules X)))
      (guardInto_boundary base rules X).symm).trans
      ((congrArg (guardInto base rules X).thenMap (glue (pulledInclude base rules X) (pulledBoundary base rules X))).trans
        (congrArg (fun map => map.thenMap (cell (pulledInclude base rules X) (pulledBoundary base rules X)))
          (guardInto_include base rules X))))

private def fromMiddle : Map (middle base rules X) (free (pulled base rules) (pulledBase base X)).old.carrier.total :=
  descend (pulledInclude base rules X) (pulledBoundary base rules X)
    (seed (newInclude base rules) (newBoundary base rules X))
    ((inputIso base rules).forward.thenMap (cell (newInclude base rules) (newBoundary base rules X)))
    ((congrArg (fun map => map.thenMap (seed (newInclude base rules) (newBoundary base rules X)))
      (guardOut_boundary base rules X).symm).trans
      ((congrArg (guardOut base rules X).thenMap (glue (newInclude base rules) (newBoundary base rules X))).trans
        (congrArg (fun map => map.thenMap (cell (newInclude base rules) (newBoundary base rules X)))
          (guardOut_include base rules X))))

private def toMiddleIso :
    Iso (free (pulled base rules) (pulledBase base X)).old.carrier.total (middle base rules X) where
  forward := toMiddle base rules X
  backward := fromMiddle base rules X
  backward_forward point := by
    induction point using Quot.ind with
    | mk value => cases value <;> rfl
  forward_backward point := by
    induction point using Quot.ind with
    | mk value => cases value <;> rfl

private abbrev originalCompare := SignatureNativePrefixCellAttachmentBaseChange.compare (oldInclude rules)
  (oldBoundary rules X) X.carrier.project (joint rules).input.project (oldFits rules X) base

/-- Pulling the actual joint attachment is strictly isomorphic to the
    joint attachment of the individually pulled labelled rules. -/
def compare : Iso (free (fun i => pullRule base (rules i)) (pullSeed base X)).old.carrier.total
    (pullObject base (free rules X).old.carrier).total :=
  let split := toMiddleIso base rules X
  let pulled := originalCompare base rules X
  { forward := split.forward.thenMap pulled.forward
    backward := pulled.backward.thenMap split.backward
    backward_forward := fun point => (congrArg split.backward.apply (pulled.backward_forward
      (split.forward.apply point))).trans (split.backward_forward point)
    forward_backward := fun point => (congrArg pulled.forward.apply (split.forward_backward
      (pulled.backward.apply point))).trans (pulled.forward_backward point) }

theorem compare_seed :
    (seedLeg (fun i => pullRule base (rules i)) (pullSeed base X)).val.thenMap (compare base rules X).forward =
      (pullMove base (seedLeg rules X)).val := rfl

theorem compare_cell (i : I) :
    (cellLeg (fun j => pullRule base (rules j)) (pullSeed base X) i).val.thenMap (compare base rules X).forward =
      (pullMove base (cellLeg rules X i)).val := rfl

theorem compare_over :
    (compare base rules X).forward.thenMap (pullObject base (free rules X).old.carrier).project =
      (free (fun i => pullRule base (rules i)) (pullSeed base X)).old.carrier.project := by
  apply SignatureNativePrefixCellAttachment.ext (newInclude base rules) (newBoundary base rules X)
  · rfl
  · rfl

def compareMove : Move (free (fun i => pullRule base (rules i)) (pullSeed base X)).old.carrier
    (pullObject base (free rules X).old.carrier) :=
  ⟨(compare base rules X).forward, compare_over base rules X⟩

end Comparison

end
end NatCubical.Glue.Sections.SignatureNativeFixedBatchBaseChange
