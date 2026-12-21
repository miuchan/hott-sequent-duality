import CubicalSignatureHypercoverLocalization
import CubicalSignatureMarkedCommaBaseChange

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.GuardedCarrierReflection.Localization

open PrincipalMatching (SortCategory)
open OperationalHypercovers (Cocycle HypercoverSystem)
open RoofLocalization (Functor Inverse)
open RoofNerves

universe u v x y

noncomputable section

variable {D : SortCategory.{u,v}} (weak : ∀ {X Y}, D.Hom X Y → Prop)

/-- Read the two actual legs of a marked roof in ordinary localization. -/
def fraction {X Y : D.Obj} (roof : Cocycle weak X Y) : (category weak).Hom X Y :=
  (category weak).thenDo (inverts weak roof.left roof.cover).inv ((includeMaps weak).map roof.right)

theorem fraction_over {X Y : D.Obj} {before after : Cocycle weak X Y}
    (move : (category weak).Hom before.apex after.apex)
    (left : (category weak).thenDo move ((includeMaps weak).map after.left) = (includeMaps weak).map before.left)
    (right : (category weak).thenDo move ((includeMaps weak).map after.right) = (includeMaps weak).map before.right) :
    fraction weak before = fraction weak after := by
  let Q := includeMaps weak
  let L := category weak
  let source := inverts weak before.left before.cover
  let target := inverts weak after.left after.cover
  have inverse : L.thenDo source.inv move = target.inv := by
    apply Inverse.cancel_right target
    exact (L.assoc _ _ _).trans ((congrArg (L.thenDo source.inv) left).trans
      (source.inv_forward.trans target.inv_forward.symm))
  exact (congrArg (L.thenDo source.inv) right.symm).trans ((L.assoc _ _ _).symm.trans
    (congrArg (fun leg => L.thenDo leg (Q.map after.right)) inverse))

theorem fraction_refines {X Y : D.Obj} {before after : Cocycle weak X Y}
    (move : Cocycle.Refinement weak before after) : fraction weak before = fraction weak after := by
  let Q := includeMaps weak
  exact fraction_over weak (Q.map move.value)
    ((Q.map_comp _ _).symm.trans (congrArg Q.map move.left))
    ((Q.map_comp _ _).symm.trans (congrArg Q.map move.right))

private theorem fraction_path {X Y : D.Obj} {before after : (Cocycle.category weak X Y).Obj}
    (steps : Nerve.EdgePath (Cocycle.category weak X Y) before after) : fraction weak before = fraction weak after := by
  induction steps with
  | constant _ => rfl
  | edge edge => exact fraction_refines weak edge
  | backward edge => exact (fraction_refines weak edge).symm
  | thenPath _ _ first next => exact first.trans next

variable (system : HypercoverSystem (D := D) weak)

private abbrev graph := SignatureHypercoverLocalization.includeGraphs system
private abbrev roofs := SignatureHypercoverLocalization.category system

/-- The roof calculus realizes the same ordinary localization as the
    word quotient, with the original objects retained literally. -/
def toRoofs : Functor (category weak) (roofs weak system) :=
  descend weak (graph weak system) (SignatureHypercoverLocalization.inverts system)

def fromRoofs : Functor (roofs weak system) (category weak) :=
  SignatureHypercoverLocalization.extend system (includeMaps weak) (fun f marked => ⟨inverts weak f marked⟩)

theorem fromRoofs_reads {X Y : D.Obj} (roof : Cocycle weak X Y) :
    (fromRoofs weak system).map (SignatureHypercoverLocalization.ofRoof roof) = fraction weak roof :=
  SignatureHypercoverLocalization.evaluate_inverse (includeMaps weak) (fun f marked => ⟨inverts weak f marked⟩)
    roof (inverts weak roof.left roof.cover)

theorem to_from : (toRoofs weak system).comp (fromRoofs weak system) = RoofNerves.Nerve.identity (category weak) := by
  apply descend_ext weak
  exact (congrArg (fun F => F.comp (fromRoofs weak system)) (descend_graph weak (graph weak system)
    (SignatureHypercoverLocalization.inverts system))).trans
    (SignatureHypercoverLocalization.factorizes system (includeMaps weak) (fun f marked => ⟨inverts weak f marked⟩))

theorem from_to : (fromRoofs weak system).comp (toRoofs weak system) = RoofNerves.Nerve.identity (roofs weak system) := by
  let inverses : ∀ {X Y} (f : D.Hom X Y), weak f → Nonempty (Inverse ((graph weak system).map f)) :=
    fun f marked => ⟨SignatureHypercoverLocalization.inverts system f marked⟩
  have onGraphs : (graph weak system).comp ((fromRoofs weak system).comp (toRoofs weak system)) = graph weak system :=
    (congrArg (fun F => F.comp (toRoofs weak system)) (SignatureHypercoverLocalization.factorizes system (includeMaps weak)
      (fun f marked => ⟨inverts weak f marked⟩))).trans
      (descend_graph weak (graph weak system) (SignatureHypercoverLocalization.inverts system))
  exact (SignatureHypercoverLocalization.extend_unique system (graph weak system) inverses _ onGraphs).trans
    (SignatureHypercoverLocalization.extend_unique system (graph weak system) inverses (RoofNerves.Nerve.identity _) rfl).symm

private theorem map_heq {C E : SortCategory} {F G : Functor C E} (same : F = G)
    {X Y : C.Obj} (arrow : C.Hom X Y) : HEq (F.map arrow) (G.map arrow) := by
  cases same
  rfl

include system in
theorem fraction_surjective {X Y : D.Obj} (arrow : (category weak).Hom X Y) :
    ∃ roof : Cocycle weak X Y, fraction weak roof = arrow := by
  obtain ⟨roof, named⟩ := Quotient.exists_rep ((toRoofs weak system).map arrow)
  have identity : (fromRoofs weak system).map ((toRoofs weak system).map arrow) = arrow :=
    eq_of_heq (map_heq (to_from weak system) arrow)
  exact ⟨roof, (fromRoofs_reads weak system roof).symm.trans ((congrArg (fromRoofs weak system).map named).trans identity)⟩

include system in
/-- Two represented arrows agree exactly when the original marked
    roofs lie in the same component of the strict refinement category. -/
theorem fraction_eq_iff {X Y : D.Obj} (before after : Cocycle weak X Y) :
    fraction weak before = fraction weak after ↔ Nonempty (Nerve.EdgePath (Cocycle.category weak X Y) before after) := by
  constructor
  · intro equal
    have restored (roof : Cocycle weak X Y) : (toRoofs weak system).map (fraction weak roof) =
        SignatureHypercoverLocalization.ofRoof roof :=
      (congrArg (toRoofs weak system).map (fromRoofs_reads weak system roof).symm).trans
        (eq_of_heq (map_heq (from_to weak system) (SignatureHypercoverLocalization.ofRoof roof)))
    exact Quotient.exact ((restored before).symm.trans ((congrArg (toRoofs weak system).map equal).trans (restored after)))
  · rintro ⟨steps⟩
    exact fraction_path weak steps

end
end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.GuardedCarrierReflection.Localization
