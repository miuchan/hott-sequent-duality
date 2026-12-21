import CubicalSignatureNativeRaisedPresentedStructural

namespace NatCubical.Glue.Sections.SignatureNativeRaisedPresentedFactor

open SignatureIdentityCompiler (Context)
open SignatureNativeRelativeKanSmallness (raised)
open SignatureNativeRaisedTableSupport (raiseObject raiseMove)
open SignatureNativeRaisedStructuralCharts (Chart composeChart)
open SignatureNativeRaisedPresentedComparison
  (Presented Witness observe observe_amalgam observe_project observe_restrict observe_old)
open SignatureNativePrefixRecursiveCellTower (Object Move Endofunctor)
open SignatureNativePrefixRecursiveFixedGuards (PreservesMonos)
open SignatureNativePrefixLoopPairLifting (Mono)

universe u

noncomputable section

variable {A : Context.{u}} {F : Endofunctor A} {G : Endofunctor (raised A)}

/-- A map from an entire raised old slice object into a presented
upper arity factors through one old carrier, monically included in
the upper model. The old factor is a natural cubical map. -/
structure Factor (chart : Chart F G) {X : Object A} {Y : Object (raised A)}
    (move : Move (raiseObject X) (G.obj Y)) where
  old : Object A
  embed : Move (raiseObject old) Y
  monic : Mono embed.val
  map : Move X (F.obj old)
  reads : ((raiseMove map).thenDo (chart.name old)).thenDo (G.map embed) = move

theorem observe_injective (chart : Chart F G) (monic : PreservesMonos G)
    {X : Object A} {Y : Object (raised A)} (embed : Move (raiseObject X) Y) (mono : Mono embed.val) (d : Nat) :
    Function.Injective (fun point : (F.obj X).total.At d => observe chart embed point) := by
  intro first next same
  have named := monic embed mono d same
  exact congrArg ULift.down ((chart.name_read_at X ⟨first⟩).symm.trans
    ((congrArg (chart.read X).val.apply named).trans (chart.name_read_at X ⟨next⟩)))

/-- Gather old representatives of all cubes of the actual source
map. The common old image reflects the whole naturality equations. -/
def factor (chart : Chart F G) (monic : PreservesMonos G) (presented : Presented chart)
    {X : Object A} {Y : Object (raised A)} (move : Move (raiseObject X) (G.obj Y)) : Factor chart move := by
  let Labels : Type (u+1) := Σ d : Nat, X.total.At d
  let chosen (i : Labels) := Classical.choice (presented Y (move.val.apply ⟨i.2⟩))
  let pieces (i : Labels) := (chosen i).old
  let views (i : Labels) := (chosen i).view
  let common := SignatureNativeRaisedProbeAmalgam.object pieces views
  let embed := SignatureNativeRaisedProbeAmalgam.embed pieces views
  let inside (i : Labels) := SignatureNativeRaisedProbeAmalgam.insert pieces views i
  let actual (i : Labels) := (F.map (inside i)).val.apply (chosen i).input
  have observed (i : Labels) : observe chart embed (actual i) = move.val.apply ⟨i.2⟩ :=
    (observe_amalgam chart pieces views i (chosen i).input).trans (chosen i).reads
  have embedMono := SignatureNativeRaisedProbeAmalgam.embed_mono pieces views
  let onOld : Move X (F.obj common) := ⟨⟨fun {d} point => actual ⟨d, point⟩,
    fun {d e} point sub => observe_injective chart monic embed embedMono e
      ((observe_restrict chart embed (actual ⟨d, point⟩) sub).symm.trans
        ((congrArg (fun value => (G.obj Y).total.restrict value sub) (observed ⟨d, point⟩)).trans
          ((move.val.natural ⟨point⟩ sub).trans (observed ⟨e, X.total.restrict point sub⟩).symm)))⟩,
    Map.equal_of_apply_eq fun {d} point => congrArg ULift.down
      ((observe_project chart embed (actual ⟨d, point⟩)).symm.trans
        ((congrArg (G.obj Y).project.apply (observed ⟨d, point⟩)).trans (congrArg (fun map => map.apply ⟨point⟩) move.property)))⟩
  exact ⟨common, embed, embedMono, onOld, Subtype.ext (Map.equal_of_apply_eq fun {d} point => observed ⟨d, point.down⟩)⟩

section Composition

variable {H : Endofunctor A} {L : Endofunctor (raised A)}
  (inner : Chart F G) (outer : Chart H L) (mono : PreservesMonos G)
  (inside : Presented inner) (outside : Presented outer)

include mono inside outside in
/-- Composition of actual presented arities is presented. The entire
old outer input is evaluated on the actual factored old inner map. -/
theorem compose : Presented (composeChart inner outer) := by
  intro Y d point
  obtain ⟨named⟩ := outside (G.obj Y) point
  let fact := factor inner mono inside named.view
  let original := (H.map fact.map).val.apply named.input
  let sent := (inner.name fact.old).thenDo (G.map fact.embed)
  let quoted := (outer.name (F.obj fact.old)).val.apply ⟨original⟩
  have reorganize : observe (composeChart inner outer) fact.embed original = observe outer sent original :=
    (congrArg (fun map => map.val.apply quoted) (L.map_comp (inner.name fact.old) (G.map fact.embed))).symm
  exact ⟨⟨fact.old, fact.embed, original, reorganize.trans
    ((observe_old outer fact.map sent named.input).symm.trans
      ((congrArg (fun move => observe outer move named.input) fact.reads).trans named.reads))⟩⟩

end Composition
end
end NatCubical.Glue.Sections.SignatureNativeRaisedPresentedFactor
