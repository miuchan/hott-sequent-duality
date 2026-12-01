import CubicalNaturalLineEquivalence

namespace NatCubical.Glue.Sections.RelativeEquivalence

open BoundSides (CubeSub)

universe u

variable {context : Presheaf.{0}} {source target : Fibrant.{0,u} context}
variable (equivalence : RelativeEquivalence source target) (face : Face context)

def includeFace : Map face.context context :=
  ⟨Subtype.val, fun _ _ => rfl⟩

abbrev partType := source.reindex (includeFace face)
abbrev partInclude := source.family.reindexFamilyMap (includeFace face)
abbrev partLift := source.family.reindexLift (includeFace face)

def restrictedForward : Map (partType (source := source) face).family.total target.family.total :=
  (partInclude (source := source) face).value.thenMap equivalence.forward.value

theorem restrictedForward_over {d : Nat} (member : (partType (source := source) face).family.total.At d) :
    ((equivalence.restrictedForward face).apply member).1 = member.1.val :=
  (equivalence.forward.over ((partInclude (source := source) face).value.apply member)).trans
    ((partInclude (source := source) face).over member)

def restrictedData : Data.{0,u} context face where
  Base := target.family.total
  Part := (partType (source := source) face).family.total
  baseOver := target.family.projection
  partOver := (partType (source := source) face).family.projection.thenMap (includeFace face)
  supported value := value.1.property
  forward := equivalence.restrictedForward face
  over := equivalence.restrictedForward_over face

section Boundary

variable {d : Nat} {base : target.family.total.At d} {extent : Extent d}
variable (boundary : Data.FibreBoundary (data := equivalence.restrictedData face) base extent)

private def projectBoundary : Data.FibreBoundary (data := Data.fullFibreData equivalence.forward) base extent where
  piece :=
    { value := fun sub active => (partInclude (source := source) face).value.apply (boundary.piece.value sub active)
      natural := fun sub next before after => ((partInclude (source := source) face).value.natural _ next).trans
        (congrArg (partInclude (source := source) face).value.apply (boundary.piece.natural sub next before after))
      congruent := fun same before after =>
        congrArg (partInclude (source := source) face).value.apply (boundary.piece.congruent same before after) }
  path := boundary.path
  pathAt := boundary.pathAt
  lower := boundary.lower
  upper := boundary.upper

private theorem projectBoundary_pull {e : Nat} (sub : CubeSub d e) :
    HEq ((equivalence.projectBoundary face boundary).pull sub) (equivalence.projectBoundary face (boundary.pull sub)) := by
  apply Data.FibreBoundary.heq_fields rfl rfl
  · intros
    rfl
  · intros
    rfl

variable (allowed : Cofibrations.original.allows extent)

private abbrev extended :=
  equivalence.fibreExtension.extend base extent True.intro allowed (equivalence.projectBoundary face boundary)

private def liftPoint (active : face.holds base.1) :
    Data.FibrePoint (data := equivalence.restrictedData face) base where
  piece := (partLift (source := source) face).lift ⟨base.1, active⟩
    (equivalence.extended face boundary allowed).piece (equivalence.extended face boundary allowed).pieceAt
  path := (equivalence.extended face boundary allowed).path
  pathAt := (equivalence.extended face boundary allowed).pathAt
  lower := (equivalence.extended face boundary allowed).lower
  upper := (equivalence.extended face boundary allowed).upper.trans
    (congrArg equivalence.forward.value.apply ((partLift (source := source) face).lift_value _ _ _).symm)

private theorem liftPoint_value (active : face.holds base.1) :
    (partInclude (source := source) face).value.apply (equivalence.liftPoint face boundary allowed active).piece =
      (equivalence.extended face boundary allowed).piece :=
  (partLift (source := source) face).lift_value ⟨base.1, active⟩
    (equivalence.extended face boundary allowed).piece (equivalence.extended face boundary allowed).pieceAt

private theorem liftPoint_pieceOn {e : Nat} (active : face.holds base.1) (sub : CubeSub d e)
    (visible : extent.holds sub) :
    (partType (source := source) face).family.total.restrict (equivalence.liftPoint face boundary allowed active).piece sub =
      boundary.piece.value sub visible := by
  let includePart := (partInclude (source := source) face).value
  apply (partLift (source := source) face).ext
  · exact Subtype.ext (boundary.pieceAt sub visible).symm
  · exact (includePart.natural (equivalence.liftPoint face boundary allowed active).piece sub).symm.trans
      ((congrArg (fun piece => source.family.total.restrict piece sub)
        (equivalence.liftPoint_value face boundary allowed active)).trans
          (equivalence.fibreExtension.pieceBoundary base extent True.intro allowed
            (equivalence.projectBoundary face boundary) sub visible))

private theorem liftPoint_pieceNatural {e : Nat} (active : face.holds base.1) (sub : CubeSub d e)
    (after : face.holds (target.family.total.restrict base sub).1) :
    (partType (source := source) face).family.total.restrict (equivalence.liftPoint face boundary allowed active).piece sub =
      (equivalence.liftPoint face (boundary.pull sub) (Cofibrations.original.pull allowed sub) after).piece := by
  let includePart := (partInclude (source := source) face).value
  let current := equivalence.liftPoint face boundary allowed active
  let allowedAfter := Cofibrations.original.pull allowed sub
  apply (partLift (source := source) face).ext
  · rfl
  · exact (includePart.natural current.piece sub).symm.trans
      ((congrArg (fun piece => source.family.total.restrict piece sub)
        (equivalence.liftPoint_value face boundary allowed active)).trans
          ((equivalence.fibreExtension.pieceNatural base extent True.intro allowed
            (equivalence.projectBoundary face boundary) sub True.intro).trans
              ((equivalence.fibreExtension.piece_congr rfl rfl (equivalence.projectBoundary_pull face boundary sub)
                True.intro True.intro allowedAfter allowedAfter).trans
                  (equivalence.liftPoint_value face (boundary.pull sub) allowedAfter after).symm)))

end Boundary

/-- Restrict just the source of an actual relative equivalence to an
    arbitrary face. Over each active parameter the same fibre extension
    applies, and both original boundary laws remain exact. -/
def restrictedExtension : Data.FibreExtension (data := equivalence.restrictedData face) (cof := Cofibrations.original) where
  extend _ _ active allowed boundary := equivalence.liftPoint face boundary allowed active
  pieceBoundary _ _ active allowed boundary sub visible :=
    equivalence.liftPoint_pieceOn face boundary allowed active sub visible
  pathBoundary base extent _ allowed boundary sub visible :=
    equivalence.fibreExtension.pathBoundary base extent True.intro allowed
      (equivalence.projectBoundary face boundary) sub visible
  pieceNatural _ _ active allowed boundary sub after :=
    equivalence.liftPoint_pieceNatural face boundary allowed active sub after
  pathNatural base extent _ allowed boundary sub _ :=
    (equivalence.fibreExtension.pathNatural base extent True.intro allowed
      (equivalence.projectBoundary face boundary) sub True.intro).trans
      (equivalence.fibreExtension.path_congr rfl rfl (equivalence.projectBoundary_pull face boundary sub)
        True.intro True.intro _ _)

end NatCubical.Glue.Sections.RelativeEquivalence
