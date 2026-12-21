import CubicalSignatureLocalizedRoofRefinements

namespace NatCubical.Glue.Sections.SignatureLocalizedSelectedRoofTransport

open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open OperationalHypercovers (Cocycle)
open RoofLocalization (Functor)
open GuardedCarrierReflection
open SignatureLocalizedRoofRefinements (StrictLift)

universe u v x y

noncomputable section

variable {S : SortCategory.{u,v}} {C : SortCategory.{x,y}}
  (F : Functor S C) (lift : StrictLift F)
  (weak : ∀ {X Y : S.Obj}, S.Hom X Y → Prop) (marked : ∀ {X Y : C.Obj}, C.Hom X Y → Prop)
  (markReads : ∀ {X Y : S.Obj} (f : S.Hom X Y), marked (F.map f) ↔ weak f)

variable {X Y : S.Obj} (R : Cocycle weak X Y)
  {W : C.Obj} (choice : S.Obj) (reads : W = F.obj choice)
  (left : C.Hom W (F.obj X)) (right : C.Hom W (F.obj Y))
  (markedLeft : marked left) (graph : C.Hom (F.obj R.apex) W)
  (triLeft : C.thenDo graph left = F.map R.left) (triRight : C.thenDo graph right = F.map R.right)

private abbrev leftIn := MarkedComma.castArrow (A := C) reads rfl left
private abbrev rightIn := MarkedComma.castArrow (A := C) reads rfl right
private abbrev graphIn := MarkedComma.castArrow (A := C) rfl reads graph

include markedLeft in
private theorem inherited : marked (leftIn F choice reads left) := by
  cases reads
  exact markedLeft

private theorem upper {X Y Z : C.Obj} (same : X = Y) (a : C.Hom X Z) :
    HEq a (MarkedComma.castArrow (A := C) same rfl a : C.Hom Y Z) := by
  cases same
  rfl

private theorem cancels {A B B' D : C.Obj} (same : B = B') (a : C.Hom A B) (b : C.Hom B D) :
    C.thenDo (MarkedComma.castArrow (A := C) rfl same a) (MarkedComma.castArrow (A := C) same rfl b) = C.thenDo a b := by
  cases same
  rfl

/-- A geometric roof over a chosen literal apex reads back in the
    source category with the same left mark and two exact legs. -/
def roof : Cocycle weak X Y where
  apex := choice
  left := lift.lift (leftIn F choice reads left)
  right := lift.lift (rightIn F choice reads right)
  cover := (markReads _).mp ((lift.reads (leftIn F choice reads left)).symm ▸ inherited F marked choice reads left markedLeft)

theorem read_left : HEq left (F.map (roof F lift weak marked markReads choice reads left right markedLeft).left) :=
  (upper reads left).trans (heq_of_eq (lift.reads (leftIn F choice reads left)).symm)

theorem read_right : HEq right (F.map (roof F lift weak marked markReads choice reads left right markedLeft).right) :=
  (upper reads right).trans (heq_of_eq (lift.reads (rightIn F choice reads right)).symm)

include lift in
private theorem reflected {A B : S.Obj} (a b : S.Hom A B) (same : F.map a = F.map b) : a = b :=
  (lift.recovers a).symm.trans ((congrArg lift.lift same).trans (lift.recovers b))

include triLeft triRight in
/-- The literal connecting graph supplies an actual source refinement,
    so the original and transported ordinary fractions agree. -/
theorem fraction_eq :
    Localization.fraction weak R = Localization.fraction weak (roof F lift weak marked markReads choice reads left right markedLeft) := by
  refine Localization.fraction_refines weak ⟨lift.lift (graphIn F weak R choice reads graph), ?_, ?_⟩
  · apply reflected F lift
    exact (F.map_comp _ _).trans
      (((congrArg (fun head => C.thenDo head (F.map (lift.lift (leftIn F choice reads left))))
        (lift.reads (graphIn F weak R choice reads graph))).trans
      (congrArg (C.thenDo (graphIn F weak R choice reads graph)) (lift.reads (leftIn F choice reads left)))).trans
        ((cancels reads graph left).trans triLeft))
  · apply reflected F lift
    exact (F.map_comp _ _).trans
      (((congrArg (fun head => C.thenDo head (F.map (lift.lift (rightIn F choice reads right))))
        (lift.reads (graphIn F weak R choice reads graph))).trans
      (congrArg (C.thenDo (graphIn F weak R choice reads graph)) (lift.reads (rightIn F choice reads right)))).trans
        ((cancels reads graph right).trans triRight))

end

noncomputable section AlreadyRecorded

variable {S : SortCategory.{u,v}} {C : SortCategory.{x,y}}
  (F : Functor S C) (lift : StrictLift F)
  (weak : ∀ {X Y : S.Obj}, S.Hom X Y → Prop)
  {X Y : S.Obj} (first next : Cocycle weak X Y)
  {W : C.Obj} (same : W = F.obj next.apex)
  (left : C.Hom W (F.obj X)) (right : C.Hom W (F.obj Y))
  (leftReads : HEq left (F.map next.left)) (rightReads : HEq right (F.map next.right))
  (graph : C.Hom (F.obj first.apex) W)
  (leftTriangle : C.thenDo graph left = F.map first.left)
  (rightTriangle : C.thenDo graph right = F.map first.right)

private theorem after_retag {D E G H : C.Obj} (source : E = G) (earlier : C.Hom D E)
    {f : C.Hom E H} {g : C.Hom G H} (reads : HEq f g) :
    C.thenDo (MarkedComma.castArrow (A := C) rfl source earlier) g = C.thenDo earlier f := by
  cases source
  cases eq_of_heq reads
  rfl

include lift same leftReads rightReads leftTriangle rightTriangle in
/-- A connecting graph and its literal geometric readings identify
    the fractions of two roofs already in the source category. -/
theorem recorded_fraction :
    Localization.fraction weak first = Localization.fraction weak next := by
  let exactGraph := MarkedComma.castArrow (A := C) rfl same graph
  let lifted := lift.lift exactGraph
  refine Localization.fraction_refines weak ⟨lifted, ?_, ?_⟩
  · apply reflected F lift
    exact (F.map_comp lifted next.left).trans
      ((congrArg (fun f => C.thenDo f (F.map next.left)) (lift.reads exactGraph)).trans
        ((after_retag same graph leftReads).trans leftTriangle))
  · apply reflected F lift
    exact (F.map_comp lifted next.right).trans
      ((congrArg (fun f => C.thenDo f (F.map next.right)) (lift.reads exactGraph)).trans
        ((after_retag same graph rightReads).trans rightTriangle))

end AlreadyRecorded

end NatCubical.Glue.Sections.SignatureLocalizedSelectedRoofTransport
