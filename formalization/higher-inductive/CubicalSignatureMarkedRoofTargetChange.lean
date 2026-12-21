import CubicalSignatureOperationalHypercovers
import CubicalSignatureAdaptiveRoofRowImage

namespace NatCubical.Glue.Sections.SignatureMarkedRoofTargetChange

open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open OperationalHypercovers (Cocycle HypercoverSystem)
open RoofLocalization (Functor Transformation)
open RoofNerves

universe u v

variable {C : SortCategory.{u,v}} (weak : ∀ {X Y}, C.Hom X Y → Prop)
  (system : HypercoverSystem (D := C) weak) {X A B : C.Obj} (arrow : C.Hom A B) (covered : weak arrow)

private abbrev Source := Cocycle.category weak X A
private abbrev Target := Cocycle.category weak X B

/-- Change only the right endpoint and retain each entire refinement. -/
def post (X : C.Obj) (arrow : C.Hom A B) : Functor (Source weak (X := X) (A := A)) (Target weak (X := X) (B := B)) where
  obj roof := ⟨roof.apex, roof.left, C.thenDo roof.right arrow, roof.cover⟩
  map {_first next} move := ⟨move.value, move.left,
    (C.assoc move.value next.right arrow).symm.trans (congrArg (fun map => C.thenDo map arrow) move.right)⟩
  map_id _ := Cocycle.Refinement.ext weak rfl
  map_comp _ _ := Cocycle.Refinement.ext weak rfl

private abbrev square (roof : Cocycle weak X B) := system.baseChange roof.right arrow covered
private abbrev PB (roof : Cocycle weak X B) := (square weak system arrow covered roof).val

/-- The chosen pullback of the whole right leg, before composing its left projection. -/
abbrev pullback (roof : Cocycle weak X B) := PB weak system arrow covered roof

/-- Pull the right leg back along the marked endpoint. The composite
    left leg is marked by the actual two left marks. -/
def pullRoof (roof : Cocycle weak X B) : Cocycle weak X A :=
  let p := PB weak system arrow covered roof
  ⟨p.apex, C.thenDo p.left roof.left, p.right, system.composition (square weak system arrow covered roof).property roof.cover⟩

/-- The projection is a strict refinement from the postcomposed
    pullback to the original roof, including both exact triangles. -/
def projection (roof : Cocycle weak X B) :
    Cocycle.Refinement weak ((post weak X arrow).obj (pullRoof weak system arrow covered roof)) roof :=
  ⟨(PB weak system arrow covered roof).left, rfl, (PB weak system arrow covered roof).square⟩

variable {first : Cocycle weak X A} {target : Cocycle weak X B}

private def raise (compares : Cocycle.Refinement weak ((post weak X arrow).obj first) target) :
    Cocycle.Refinement weak first (pullRoof weak system arrow covered target) :=
  let p := PB weak system arrow covered target
  let lifted := p.lift compares.value first.right compares.right
  ⟨lifted,
    (C.assoc lifted p.left target.left).symm.trans
      ((congrArg (fun map => C.thenDo map target.left) (p.lift_left _ _ compares.right)).trans compares.left),
    p.lift_right _ _ compares.right⟩

private def lower (compares : Cocycle.Refinement weak first (pullRoof weak system arrow covered target)) :
    Cocycle.Refinement weak ((post weak X arrow).obj first) target :=
  (Target weak).thenDo ((post weak X arrow).map compares) (projection weak system arrow covered target)

private theorem lower_raise (compares : Cocycle.Refinement weak ((post weak X arrow).obj first) target) :
    lower weak system arrow covered (raise weak system arrow covered compares) = compares :=
  Cocycle.Refinement.ext weak ((PB weak system arrow covered target).lift_left _ _ compares.right)

private theorem raise_lower (compares : Cocycle.Refinement weak first (pullRoof weak system arrow covered target)) :
    raise weak system arrow covered (lower weak system arrow covered compares) = compares :=
  Cocycle.Refinement.ext weak (((PB weak system arrow covered target).unique _ _ _ compares.value rfl compares.right).symm)

private theorem lower_injective {one next : Cocycle.Refinement weak first (pullRoof weak system arrow covered target)}
    (same : lower weak system arrow covered one = lower weak system arrow covered next) : one = next :=
  (raise_lower weak system arrow covered one).symm.trans
    ((congrArg (raise weak system arrow covered) same).trans (raise_lower weak system arrow covered next))

private def pullMap {first next : Cocycle weak X B} (move : Cocycle.Refinement weak first next) :
    Cocycle.Refinement weak (pullRoof weak system arrow covered first) (pullRoof weak system arrow covered next) :=
  raise weak system arrow covered ((Target weak).thenDo (projection weak system arrow covered first) move)

private theorem lower_pullMap {first next : Cocycle weak X B} (move : Cocycle.Refinement weak first next) :
    lower weak system arrow covered (pullMap weak system arrow covered move) =
      (Target weak).thenDo (projection weak system arrow covered first) move :=
  lower_raise weak system arrow covered _

private theorem lower_pre {before after : Cocycle weak X A} {target : Cocycle weak X B}
    (start : Cocycle.Refinement weak before after) (finish : Cocycle.Refinement weak after (pullRoof weak system arrow covered target)) :
    lower weak system arrow covered ((Source weak).thenDo start finish) =
      (Target weak).thenDo ((post weak X arrow).map start) (lower weak system arrow covered finish) :=
  Cocycle.Refinement.ext weak (C.assoc _ _ _)

private theorem lower_post {before : Cocycle weak X A} {through after : Cocycle weak X B}
    (start : Cocycle.Refinement weak before (pullRoof weak system arrow covered through)) (finish : Cocycle.Refinement weak through after) :
    lower weak system arrow covered ((Source weak).thenDo start (pullMap weak system arrow covered finish)) =
      (Target weak).thenDo (lower weak system arrow covered start) finish :=
  (lower_pre weak system arrow covered start (pullMap weak system arrow covered finish)).trans
    ((congrArg ((Target weak).thenDo ((post weak X arrow).map start)) (lower_pullMap weak system arrow covered finish)).trans
      ((Target weak).assoc _ _ _).symm)

/-- Right pullback is an actual functor on strict refinements. -/
def pull (X : C.Obj) : Functor (Target weak (X := X) (B := B)) (Source weak (X := X) (A := A)) where
  obj := pullRoof weak system arrow covered
  map := pullMap weak system arrow covered
  map_id roof := by
    apply lower_injective weak system arrow covered
    exact (lower_pullMap weak system arrow covered ((Target weak).id roof)).trans
      (((Target weak).then_id _).trans ((Target weak).id_then _).symm)
  map_comp first next := by
    apply lower_injective weak system arrow covered
    exact (lower_pullMap weak system arrow covered ((Target weak).thenDo first next)).trans
      (((Target weak).assoc _ _ _).symm.trans
        ((congrArg (fun map => (Target weak).thenDo map next) (lower_pullMap weak system arrow covered first).symm).trans
          (lower_post weak system arrow covered (pullMap weak system arrow covered first) next).symm))

theorem pull_left {first next : Cocycle weak X B} (move : Cocycle.Refinement weak first next) :
    C.thenDo ((pull weak system arrow covered X).map move).value (pullback weak system arrow covered next).left =
      C.thenDo (pullback weak system arrow covered first).left move.value :=
  congrArg Cocycle.Refinement.value (lower_pullMap weak system arrow covered move)

theorem pull_right {first next : Cocycle weak X B} (move : Cocycle.Refinement weak first next) :
    C.thenDo ((pull weak system arrow covered X).map move).value (pullback weak system arrow covered next).right =
      (pullback weak system arrow covered first).right :=
  ((pull weak system arrow covered X).map move).right

private def unitArrow (roof : Cocycle weak X A) :
    Cocycle.Refinement weak roof (pullRoof weak system arrow covered ((post weak X arrow).obj roof)) :=
  raise weak system arrow covered ((Target weak).id ((post weak X arrow).obj roof))

private theorem lower_unit (roof : Cocycle weak X A) :
    lower weak system arrow covered (unitArrow weak system arrow covered roof) = (Target weak).id ((post weak X arrow).obj roof) :=
  lower_raise weak system arrow covered _

/-- The unit is the graph into the actual pullback of the postcomposed right leg. -/
def unit (X : C.Obj) : Transformation (Nerve.identity (Source weak (X := X) (A := A)))
    ((post weak X arrow).comp (pull weak system arrow covered X)) where
  component := unitArrow weak system arrow covered
  natural {first next} move := by
    apply lower_injective weak system arrow covered
    exact (lower_pre weak system arrow covered move (unitArrow weak system arrow covered next)).trans
      ((congrArg ((Target weak).thenDo ((post weak X arrow).map move)) (lower_unit weak system arrow covered next)).trans
        (((Target weak).then_id _).trans (((Target weak).id_then _).symm.trans
          ((congrArg (fun prior => (Target weak).thenDo prior ((post weak X arrow).map move))
            (lower_unit weak system arrow covered first).symm).trans
            (lower_post weak system arrow covered (unitArrow weak system arrow covered first) ((post weak X arrow).map move)).symm))))

/-- Project the pullback to the original roof, by strict refinement. -/
def counit (X : C.Obj) : Transformation ((pull weak system arrow covered X).comp (post weak X arrow))
    (Nerve.identity (Target weak (X := X) (B := B))) where
  component := projection weak system arrow covered
  natural f := lower_pullMap weak system arrow covered f

/-- Postcomposition by a mark and strict pullback give both homotopies
    on the full roof nerves, respecting every ordinal substitution. -/
def sourceHomotopy (X : C.Obj) := Nerve.transformationHomotopy (unit weak system arrow covered X)

def targetHomotopy (X : C.Obj) := Nerve.transformationHomotopy (counit weak system arrow covered X)

end NatCubical.Glue.Sections.SignatureMarkedRoofTargetChange
