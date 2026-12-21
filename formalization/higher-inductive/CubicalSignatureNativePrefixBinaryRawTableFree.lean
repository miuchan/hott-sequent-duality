import CubicalSignatureNativePrefixBinaryRawTable
import CubicalSignatureNativePrefixRecursiveBeforeColimit

namespace NatCubical.Glue.Sections.SignatureNativePrefixBinaryRawTable

open SignatureIdentityCompiler (Context)
open SignatureNativeGuardedCellCorners (onePoint)
open SignatureNativeGuardedCellFilling (faceContext)
open SignatureNativePrefixRelativeMapSpaces (Product tensor)
open SignatureNativePrefixRecursiveCellTower (Stage Object Move Endofunctor)
open SignatureNativePrefixRecursiveCellTower.Directed (Diagram)
open PrincipalMatching (DirectedStages OrdinalShape)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CubicalMaps (Iso)

universe u

noncomputable section

private theorem injective_at {A B : Context.{u}} (iso : Iso A B) (d : Nat) :
    Function.Injective (@iso.forward.apply d) := by
  intro first next same
  exact (iso.backward_forward first).symm.trans
    ((congrArg iso.backward.apply same).trans (iso.backward_forward next))

private theorem chart_continuity {A Clock : Context.{u}} {I : DirectedStages.{u}}
    (system : Diagram A I) (F : Endofunctor A)
    (chart : ∀ X, Iso (F.obj X).total (Product (Product X.total X.total) Clock))
    (naturality : ∀ {X Y} (move : Move X Y), (F.map move).val.thenMap (chart Y).forward =
      (chart X).forward.thenMap (tensor (tensor move.val move.val) (Map.identityMap Clock))) :
    (system.cocone.map F).Pointwise := by
  have read {X Y : Object A} {d : Nat} (move : Move X Y) (term : (F.obj X).total.At d) :=
    congrArg (fun map => map.apply term) (naturality move)
  constructor
  · intro d point
    let observed := (chart system.colimit).forward.apply point
    obtain ⟨a, x, atX⟩ := system.chain.represented observed.1.1
    obtain ⟨b, y, atY⟩ := system.chain.represented observed.1.2
    obtain ⟨c, fromA, fromB⟩ := I.upper a b
    let atC : (Product (Product (system.objects c).total (system.objects c).total) Clock).At d :=
      ⟨⟨(system.move fromA).val.apply x, (system.move fromB).val.apply y⟩, observed.2⟩
    refine ⟨c, (chart (system.objects c)).backward.apply atC, injective_at (chart system.colimit) d ?_⟩
    change (chart system.colimit).forward.apply ((F.map (system.leg c)).val.apply _) = observed
    have keepX := (congrArg (fun map => map.val.apply x) (system.leg_commutes fromA)).trans atX
    have keepY := (congrArg (fun map => map.val.apply y) (system.leg_commutes fromB)).trans atY
    exact (read (system.leg c) _).trans
      ((congrArg (tensor (tensor (system.leg c).val (system.leg c).val) (Map.identityMap Clock)).apply
        ((chart (system.objects c)).forward_backward atC)).trans (Prod.ext (Prod.ext keepX keepY) rfl))
  · intro a b d first next same
    let firstRead := (chart (system.objects a)).forward.apply first
    let nextRead := (chart (system.objects b)).forward.apply next
    have readEq := (read (system.leg a) first).symm.trans
      ((congrArg (chart system.colimit).forward.apply same).trans (read (system.leg b) next))
    have left := congrArg (fun pair => pair.1.1) readEq
    have right := congrArg (fun pair => pair.1.2) readEq
    have clock : firstRead.2 = nextRead.2 := congrArg Prod.snd readEq
    obtain ⟨c, ac, bc, firstEq⟩ := (system.chain.inclusion_equal_iff firstRead.1.1 nextRead.1.1).1 left
    obtain ⟨e, ae, be, nextEq⟩ := (system.chain.inclusion_equal_iff firstRead.1.2 nextRead.1.2).1 right
    obtain ⟨o, co, eo⟩ := I.upper c e
    have together {c : I.Stage} (ac : I.reaches a c) (bc : I.reaches b c) (co : I.reaches c o)
        {x : (system.objects a).total.At d} {y : (system.objects b).total.At d}
        (eq : (system.move ac).val.apply x = (system.move bc).val.apply y) :
        (system.move (I.trans ac co)).val.apply x = (system.move (I.trans bc co)).val.apply y :=
      (system.chain.compose ac co x).symm.trans
        ((congrArg (system.move co).val.apply eq).trans (system.chain.compose bc co y))
    refine ⟨o, I.trans ac co, I.trans bc co, injective_at (chart (system.objects o)) d ?_⟩
    have sameCoordinates :
        ((chart (system.objects a)).forward.thenMap
          (tensor (tensor (system.move (I.trans ac co)).val (system.move (I.trans ac co)).val) (Map.identityMap Clock))).apply first =
        ((chart (system.objects b)).forward.thenMap
          (tensor (tensor (system.move (I.trans bc co)).val (system.move (I.trans bc co)).val) (Map.identityMap Clock))).apply next :=
      Prod.ext (Prod.ext (together ac bc co firstEq) (together ae be eo nextEq)) clock
    exact (read (system.move (I.trans ac co)) first).trans
      (sameCoordinates.trans (read (system.move (I.trans bc co)) next).symm)

variable {K : Context.{u}} (face : CofibrantParameterFace Cofibrations.original K)
  {I : DirectedStages.{u}} (system : Diagram onePoint.{u+1} I)

/-- Both external argument slots are read at a common stage of any
    directed carrier diagram, retaining the original clock. -/
theorem input_continuous : (system.cocone.map (theory face).input).Pointwise :=
  chart_continuity system (theory face).input (arityIso face) (fun move => arityIso_change face move)

/-- The same comparison retains membership in the original fixed guard. -/
theorem guard_continuous : (system.cocone.map (theory face).guard).Pointwise :=
  chart_continuity system (theory face).guard (guardIso face) (fun move => guardIso_change face move)

open SignatureNativePrefixRecursiveCellTower.Ordinal in
/-- The binary guarded external operation completes from any original
    partial stage over the terminal index on an order with no last stage. -/
def completion {O : OrdinalShape.{u}} (base : Stage (theory face)) (seed : O.Index)
    (noLast : ∀ a, ∃ b, O.before a b) : (FromStage.history (O := O) (theory face) base seed).Complete :=
  let before := (FromStage.history (O := O) (theory face) base seed).before
  FromStage.completion (theory face) base seed noLast (input_continuous face before) (guard_continuous face before)

end
end NatCubical.Glue.Sections.SignatureNativePrefixBinaryRawTable
