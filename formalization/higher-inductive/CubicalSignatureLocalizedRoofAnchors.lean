import CubicalSignatureLocalizedRoofWordDescent

namespace NatCubical.Glue.Sections.SignatureLocalizedRoofAnchors

open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open OperationalHypercovers (Cocycle HypercoverSystem)
open RoofLocalization (Functor)
open GuardedCarrierReflection
open SignatureHypercoverSpanComposition (graph)
open SignatureLocalizedRoofWordDescent (Roof Normalization postcompose fromSelected)
open SignatureLocalizedRoofRefinements (StrictLift lift_roof)

universe u v x y

noncomputable section

variable {S : SortCategory.{u,v}} {C : SortCategory.{x,y}} (present : Functor S C)
  (marked : ∀ {X Y}, C.Hom X Y → Prop) (system : HypercoverSystem marked)
  (weak : ∀ {X Y}, S.Hom X Y → Prop)
  (agrees : ∀ {X Y : S.Obj} (arrow : S.Hom X Y), marked (present.map arrow) ↔ weak arrow)

def presentRoof {X Y : S.Obj} (roof : Cocycle weak X Y) : Roof present marked X Y where
  apex := present.obj roof.apex
  left := present.map roof.left
  right := present.map roof.right
  cover := (agrees roof.left).mpr roof.cover

/-- Exact readings of the apex and both legs of a source roof. -/
structure Readback {X Y : S.Obj} (geometric : Roof present marked X Y) (roof : Cocycle weak X Y) where
  apex : geometric.apex = present.obj roof.apex
  left : HEq geometric.left (present.map roof.left)
  right : HEq geometric.right (present.map roof.right)

theorem readback_of_eq {X Y : S.Obj} {geometric : Roof present marked X Y} {roof : Cocycle weak X Y}
    (same : geometric = presentRoof present marked weak agrees roof) :
    Readback present marked weak geometric roof := by
  cases same
  exact ⟨rfl, HEq.rfl, HEq.rfl⟩

/-- Exact lifting of both legs of a geometric roof with a source
    apex respects the original inherited left mark. -/
theorem lift_inherited (strict : StrictLift present) {X Y : S.Obj}
    (geometric : Roof present marked X Y) (apex : S.Obj) (reads : geometric.apex = present.obj apex) :
    ∃ chosen : Cocycle weak X Y, presentRoof present marked weak agrees chosen = geometric := by
  obtain ⟨selected, image⟩ := lift_roof present marked strict geometric apex reads
  exact ⟨⟨selected.apex, selected.left, selected.right, (agrees selected.left).mp selected.cover⟩, image⟩

def selectRoof (strict : StrictLift present) {X Y : S.Obj}
    (geometric : Roof present marked X Y) (apex : S.Obj) (reads : geometric.apex = present.obj apex) : Cocycle weak X Y :=
  Classical.choose (lift_inherited present marked weak agrees strict geometric apex reads)

theorem selectRoof_image (strict : StrictLift present) {X Y : S.Obj}
    (geometric : Roof present marked X Y) (apex : S.Obj) (reads : geometric.apex = present.obj apex) :
    presentRoof present marked weak agrees (selectRoof present marked weak agrees strict geometric apex reads) = geometric :=
  Classical.choose_spec (lift_inherited present marked weak agrees strict geometric apex reads)

include system agrees in
private theorem weak_id (X : S.Obj) : weak (S.id X) :=
  (agrees (S.id X)).mp ((present.map_id X).symm ▸ system.identities (present.obj X))

/-- The source identity roof, with both legs literal identities. -/
def selectedIdentity (X : S.Obj) : Cocycle weak X X :=
  ⟨X, S.id X, S.id X, weak_id present marked system weak agrees X⟩

theorem selectedIdentity_image (X : S.Obj) :
    presentRoof present marked weak agrees (selectedIdentity present marked system weak agrees X) =
      graph system (C.id (present.obj X)) := by
  change Cocycle.mk (present.obj X) (present.map (S.id X)) (present.map (S.id X)) _ =
    Cocycle.mk (present.obj X) (C.id (present.obj X)) (C.id (present.obj X)) _
  congr 1 <;> exact present.map_id X

theorem selectedIdentity_reads (X : S.Obj) :
    Localization.fraction weak (selectedIdentity present marked system weak agrees X) = (Localization.category weak).id X :=
  let Q := Localization.includeMaps weak
  let L := Localization.category weak
  let identity := (Localization.inverts weak (S.id X) (weak_id present marked system weak agrees X)).inv_of_id (Q.map_id X)
  (congrArg (fun left => L.thenDo left (Q.map (S.id X))) identity).trans ((L.id_then _).trans (Q.map_id X))

def sourcePostcompose {X Y Z : S.Obj} (roof : Cocycle weak X Y) (f : S.Hom Y Z) : Cocycle weak X Z :=
  ⟨roof.apex, roof.left, S.thenDo roof.right f, roof.cover⟩

theorem sourcePostcompose_reads {X Y Z : S.Obj} (roof : Cocycle weak X Y) (f : S.Hom Y Z) :
    Localization.fraction weak (sourcePostcompose weak roof f) =
      (Localization.category weak).thenDo (Localization.fraction weak roof) ((Localization.includeMaps weak).map f) :=
  let Q := Localization.includeMaps weak
  let L := Localization.category weak
  let inverse := (Localization.inverts weak roof.left roof.cover).inv
  (congrArg (L.thenDo inverse) (Q.map_comp roof.right f)).trans (L.assoc _ _ _).symm

theorem sourcePostcompose_image {X Y Z : S.Obj} (roof : Cocycle weak X Y) (f : S.Hom Y Z) :
    presentRoof present marked weak agrees (sourcePostcompose weak roof f) =
      postcompose present marked (presentRoof present marked weak agrees roof) f := by
  change Cocycle.mk (present.obj roof.apex) (present.map roof.left) (present.map (S.thenDo roof.right f)) _ =
    Cocycle.mk (present.obj roof.apex) (present.map roof.left) (C.thenDo (present.map roof.right) (present.map f)) _
  exact congrArg (fun arrow => Cocycle.mk (present.obj roof.apex) (present.map roof.left) arrow ((agrees roof.left).mpr roof.cover))
    (present.map_comp roof.right f)

variable (normal : ∀ {X Y : S.Obj}, Roof present marked X Y → Cocycle weak X Y)
  (anchor : ∀ {X Y : S.Obj} (roof : Cocycle weak X Y),
    Localization.fraction weak (normal (presentRoof present marked weak agrees roof)) = Localization.fraction weak roof)

include anchor in
/-- Anchoring the selected roof representatives gives the unit law
    for the same normalization, by its literal selected identity. -/
theorem unit_of_anchors (X : S.Obj) :
    Localization.fraction weak (normal (graph system (C.id (present.obj X)))) = (Localization.category weak).id X :=
  (congrArg (fun roof => Localization.fraction weak (normal roof)) (selectedIdentity_image present marked system weak agrees X).symm).trans
    ((anchor (selectedIdentity present marked system weak agrees X)).trans (selectedIdentity_reads present marked system weak agrees X))

include anchor in
/-- Once both selected representatives anchor, postcomposition by
    any original strict arrow follows from the literal source roof. -/
theorem postcompose_of_anchors {X Y Z : S.Obj} (roof : Cocycle weak X Y) (f : S.Hom Y Z) :
    Localization.fraction weak (normal (postcompose present marked (presentRoof present marked weak agrees roof) f)) =
      (Localization.category weak).thenDo (Localization.fraction weak (normal (presentRoof present marked weak agrees roof)))
        ((Localization.includeMaps weak).map f) :=
  (congrArg (fun upper => Localization.fraction weak (normal upper)) (sourcePostcompose_image present marked weak agrees roof f).symm).trans
    ((anchor (sourcePostcompose weak roof f)).trans ((sourcePostcompose_reads weak roof f).trans
      (congrArg (fun before => (Localization.category weak).thenDo before ((Localization.includeMaps weak).map f))
        (anchor roof).symm)))

include anchor in
/-- A geometrically correct roof normalization that respects strict
    refinements and anchors selected roofs acts on arbitrary source
    words, including all inherited inverse generators. -/
def normalization_of_anchors
    (image : ∀ {X Y : S.Obj} (roof : Roof present marked X Y),
      Localization.fraction marked (presentRoof present marked weak agrees (normal roof)) = Localization.fraction marked roof)
    (refine : ∀ {X Y : S.Obj} {first next : Roof present marked X Y},
      Cocycle.Refinement marked first next → Localization.fraction weak (normal first) = Localization.fraction weak (normal next)) :
    Normalization present marked system weak :=
  fromSelected present marked system weak normal (presentRoof present marked weak agrees) image refine
    (unit_of_anchors present marked system weak agrees normal anchor)
    (postcompose_of_anchors present marked weak agrees normal anchor)

end
end NatCubical.Glue.Sections.SignatureLocalizedRoofAnchors
