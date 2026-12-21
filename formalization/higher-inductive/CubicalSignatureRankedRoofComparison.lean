import CubicalSignatureRankedArrowRestriction
import CubicalSignatureAdaptiveRoofRowImage

namespace NatCubical.Glue.Sections.SignatureRankedRoofComparison

open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open OperationalHypercovers (Pullback Cocycle HypercoverSystem)
open RoofLocalization (Functor Transformation)
open SignatureRankedArrowCalculus (Cotensor Restriction)
open SignatureRankedArrowCalculus.Cotensor (Cube constantCube thenCube constant_then then_constant then_post unit_then then_unit then_assoc)

universe u v

variable {C : SortCategory.{u,v}} (T : Cotensor C) (weak : ∀ {X Y}, C.Hom X Y → Prop)

/-- The left leg is marked on the original source, and the entire right
    leg varies in the given rank of the cotensor. -/
structure Roof (X Y : C.Obj) where
  apex : C.Obj
  left : C.Hom apex X
  right : T.Cube apex Y
  cover : weak left

/-- A parametrized refinement uses the same whole cube on both legs. -/
structure Refinement {X Y : C.Obj} (before after : Roof T weak X Y) where
  value : T.Cube before.apex after.apex
  left : C.thenDo value (T.power.map after.left) = constantCube T before.left
  right : thenCube T value after.right = before.right

namespace Refinement

variable {T weak} {X Y : C.Obj} {first next last : Roof T weak X Y}

theorem ext {f g : Refinement T weak first next} (same : f.value = g.value) : f = g := by
  rcases f with ⟨f, _, _⟩
  rcases g with ⟨g, _, _⟩
  cases same
  rfl

def id (roof : Roof T weak X Y) : Refinement T weak roof roof :=
  ⟨T.constant roof.apex, (T.constant_natural roof.left).symm, unit_then T roof.right⟩

def comp (f : Refinement T weak first next) (g : Refinement T weak next last) : Refinement T weak first last :=
  ⟨thenCube T f.value g.value,
    (then_post T f.value g.value last.left).trans
      ((congrArg (thenCube T f.value) g.left).trans ((then_constant T f.value next.left).trans f.left)),
    (then_assoc T f.value g.value last.right).trans ((congrArg (thenCube T f.value) g.right).trans f.right)⟩

end Refinement

def category (X Y : C.Obj) : SortCategory.{max u v,v} where
  Obj := Roof T weak X Y
  Hom := Refinement T weak
  id := Refinement.id
  thenDo := Refinement.comp
  id_then f := Refinement.ext (unit_then T f.value)
  then_id f := Refinement.ext (then_unit T f.value)
  assoc f g h := Refinement.ext (then_assoc T f.value g.value h.value)

variable {X Y : C.Obj}

private abbrev Ranked := category T weak X Y
private abbrev Ordinary := Cocycle.category weak X (T.power.obj Y)

private def retainRoof (roof : Cocycle weak X (T.power.obj Y)) : Roof T weak X Y :=
  ⟨roof.apex, roof.left, roof.right, roof.cover⟩

private def retainRefinement {first next : Cocycle weak X (T.power.obj Y)} (f : Cocycle.Refinement weak first next) :
    Refinement T weak (retainRoof T weak first) (retainRoof T weak next) :=
  ⟨constantCube T f.value,
    (C.assoc _ _ _).trans ((congrArg (C.thenDo f.value) (T.constant_natural next.left).symm).trans
      ((C.assoc _ _ _).symm.trans (congrArg (constantCube T) f.left))),
    (constant_then T f.value next.right).trans f.right⟩

/-- An ordinary refinement is read as the same constant cube in every
    coordinate. The right leg already has the full parameter rank. -/
def includeOrdinary (X Y : C.Obj) : Functor (Ordinary T weak (X := X) (Y := Y)) (Ranked T weak (X := X) (Y := Y)) where
  obj := retainRoof T weak
  map := retainRefinement T weak
  map_id roof := Refinement.ext (C.id_then (T.constant roof.apex))
  map_comp f g := Refinement.ext ((C.assoc f.value g.value (T.constant _)).trans
    (constant_then T f.value (constantCube T g.value)).symm)

variable (hyper : HypercoverSystem (D := C) weak)
  (keeps : ∀ {X Y} (f : C.Hom X Y), weak f → weak (T.power.map f))

private abbrev relative (roof : Roof T weak X Y) :=
  hyper.baseChange (T.constant X) (T.power.map roof.left) (keeps roof.left roof.cover)

private abbrev cone (roof : Roof T weak X Y) := (relative T weak hyper keeps roof).val

/-- The ordinary replacement of a ranked roof uses the marked relative
    cotensor pullback and reads the original right leg on its whole curve. -/
def relativeRoof (roof : Roof T weak X Y) : Cocycle weak X (T.power.obj Y) :=
  let p := cone T weak hyper keeps roof
  ⟨p.apex, p.left, thenCube T p.right roof.right, (relative T weak hyper keeps roof).property⟩

private theorem relative_square {first next : Roof T weak X Y} (f : Refinement T weak first next) :
    C.thenDo (cone T weak hyper keeps first).left (T.constant X) =
      C.thenDo (thenCube T (cone T weak hyper keeps first).right f.value) (T.power.map next.left) :=
  let p := cone T weak hyper keeps first
  p.square.trans (((then_post T p.right f.value next.left).trans
    ((congrArg (thenCube T p.right) f.left).trans (then_constant T p.right first.left))).symm)

variable {T weak hyper keeps}

private def witness {first next : Roof T weak X Y} (f : Refinement T weak first next) :
    C.Hom (cone T weak hyper keeps first).apex (cone T weak hyper keeps next).apex :=
  (cone T weak hyper keeps next).lift (cone T weak hyper keeps first).left
    (thenCube T (cone T weak hyper keeps first).right f.value) (relative_square T weak hyper keeps f)

private theorem witness_left {first next : Roof T weak X Y} (f : Refinement T weak first next) :
    C.thenDo (witness (hyper := hyper) (keeps := keeps) f) (cone T weak hyper keeps next).left =
      (cone T weak hyper keeps first).left :=
  (cone T weak hyper keeps next).lift_left _ _ (relative_square T weak hyper keeps f)

private theorem witness_right {first next : Roof T weak X Y} (f : Refinement T weak first next) :
    C.thenDo (witness (hyper := hyper) (keeps := keeps) f) (cone T weak hyper keeps next).right =
      thenCube T (cone T weak hyper keeps first).right f.value :=
  (cone T weak hyper keeps next).lift_right _ _ (relative_square T weak hyper keeps f)

private theorem prethen {A B C' D : C.Obj} (f : C.Hom A B) (g : T.Cube B C') (h : T.Cube C' D) :
    C.thenDo f (thenCube T g h) = thenCube T (C.thenDo f g) h :=
  (C.assoc f g (T.extend h)).symm

private def replaceRefinement {first next : Roof T weak X Y} (f : Refinement T weak first next) :
    Cocycle.Refinement weak (relativeRoof T weak hyper keeps first) (relativeRoof T weak hyper keeps next) :=
  ⟨witness f, witness_left f,
    (prethen _ _ _).trans ((congrArg (fun map => thenCube T map next.right) (witness_right f)).trans
      ((then_assoc T _ _ _).trans (congrArg (thenCube T (cone T weak hyper keeps first).right) f.right)))⟩

private theorem pullback_ext {A B D P : C.Obj} {a : C.Hom A D} {b : C.Hom B D}
    (last : Pullback a b) {f g : C.Hom P last.apex}
    (left : C.thenDo f last.left = C.thenDo g last.left) (right : C.thenDo f last.right = C.thenDo g last.right) : f = g := by
  have square := (C.assoc f last.left a).trans ((congrArg (C.thenDo f) last.square).trans (C.assoc f last.right b).symm)
  exact (last.unique _ _ square f rfl rfl).trans ((last.unique _ _ square g left.symm right.symm).symm)

variable (T weak hyper keeps)

/-- The relative cotensor makes every parametrized refinement strict
    on the replacement apex, before taking any components. -/
def replacement (X Y : C.Obj) : Functor (Ranked T weak (X := X) (Y := Y)) (Ordinary T weak (X := X) (Y := Y)) where
  obj := relativeRoof T weak hyper keeps
  map := replaceRefinement
  map_id r := Cocycle.Refinement.ext weak (pullback_ext (cone T weak hyper keeps r)
    ((witness_left (Refinement.id r)).trans (C.id_then _).symm)
    ((witness_right (Refinement.id r)).trans ((then_unit T _).trans (C.id_then _).symm)))
  map_comp {a b c} f g := by
    apply Cocycle.Refinement.ext weak
    apply pullback_ext (cone T weak hyper keeps c)
    · exact (witness_left (Refinement.comp f g)).trans
        ((C.assoc _ _ _).trans ((congrArg (C.thenDo (witness (hyper := hyper) (keeps := keeps) f))
          (witness_left g)).trans (witness_left f))).symm
    · exact (witness_right (Refinement.comp f g)).trans
        ((then_assoc T _ _ _).symm.trans
          ((congrArg (fun map => thenCube T map g.value) (witness_right f).symm).trans
            ((prethen _ _ _).symm.trans
              ((congrArg (C.thenDo (witness (hyper := hyper) (keeps := keeps) f)) (witness_right g).symm).trans
                (C.assoc _ _ _).symm))))

/-- Read the whole comparison curve, giving the transformation from
    the included ordinary replacement to the original ranked roof. -/
def evaluation (X Y : C.Obj) : Transformation ((replacement T weak hyper keeps X Y).comp (includeOrdinary T weak X Y))
    (RoofNerves.Nerve.identity (Ranked T weak (X := X) (Y := Y))) where
  component r := ⟨(cone T weak hyper keeps r).right, (cone T weak hyper keeps r).square.symm, rfl⟩
  natural f := Refinement.ext ((constant_then T (witness (hyper := hyper) (keeps := keeps) f) _).trans (witness_right f))

private abbrev constantSquare (r : Roof T weak X Y) := T.constant_natural r.left

private def cap (r : Roof T weak X Y) : C.Hom r.apex (cone T weak hyper keeps r).apex :=
  (cone T weak hyper keeps r).lift r.left (T.constant r.apex) (constantSquare T weak r)

private theorem cap_left (r : Roof T weak X Y) : C.thenDo (cap T weak hyper keeps r) (cone T weak hyper keeps r).left = r.left :=
  (cone T weak hyper keeps r).lift_left r.left (T.constant r.apex) (constantSquare T weak r)

private theorem cap_right (r : Roof T weak X Y) :
    C.thenDo (cap T weak hyper keeps r) (cone T weak hyper keeps r).right = T.constant r.apex :=
  (cone T weak hyper keeps r).lift_right r.left (T.constant r.apex) (constantSquare T weak r)

/-- The constant section induces the reverse comparison on ordinary
    refinements, again in their full category. -/
def constant (X Y : C.Obj) : Transformation (RoofNerves.Nerve.identity (Ordinary T weak (X := X) (Y := Y)))
    ((includeOrdinary T weak X Y).comp (replacement T weak hyper keeps X Y)) where
  component r :=
    let orig := retainRoof T weak r
    ⟨cap T weak hyper keeps orig, cap_left T weak hyper keeps orig,
      (prethen _ _ _).trans ((congrArg (fun move => thenCube T move r.right) (cap_right T weak hyper keeps orig)).trans
        (unit_then T r.right))⟩
  natural {a b} f := by
    let before := retainRoof T weak a
    let after := retainRoof T weak b
    let observed := retainRefinement T weak f
    apply Cocycle.Refinement.ext weak
    apply pullback_ext (cone T weak hyper keeps after)
    · exact ((C.assoc _ _ _).trans ((congrArg (C.thenDo f.value) (cap_left T weak hyper keeps after)).trans f.left)).trans
        ((C.assoc _ _ _).trans ((congrArg (C.thenDo (cap T weak hyper keeps before)) (witness_left observed)).trans
          (cap_left T weak hyper keeps before))).symm
    · exact ((C.assoc _ _ _).trans (congrArg (C.thenDo f.value) (cap_right T weak hyper keeps after))).trans
        ((C.assoc _ _ _).trans ((congrArg (C.thenDo (cap T weak hyper keeps before)) (witness_right observed)).trans
          ((prethen _ _ _).trans ((congrArg (fun move => thenCube T move observed.value)
            (cap_right T weak hyper keeps before)).trans (unit_then T observed.value))))).symm

/-- The comparison on ranked nerves retains all ordinal substitutions. -/
def simplicialEvaluation (X Y : C.Obj) :=
  RoofNerves.Nerve.transformationHomotopy (evaluation T weak hyper keeps X Y)

/-- The other composite is homotopic to the identity on the ordinary roof nerve. -/
def simplicialConstant (X Y : C.Obj) :=
  RoofNerves.Nerve.transformationHomotopy (constant T weak hyper keeps X Y)

section RestrictRank

variable {T} {U : Cotensor C} (σ : Restriction T U)

private def restrictRoof (roof : Roof T weak X Y) : Roof U weak X Y :=
  ⟨roof.apex, roof.left, σ.cube roof.right, roof.cover⟩

private def restrictRefinement {first next : Roof T weak X Y} (f : Refinement T weak first next) :
    Refinement U weak (restrictRoof weak σ first) (restrictRoof weak σ next) :=
  ⟨σ.cube f.value,
    (σ.cube_post f.value next.left).symm.trans
      ((congrArg σ.cube f.left).trans (σ.cube_constant first.left)),
    (σ.cube_then f.value next.right).symm.trans (congrArg σ.cube f.right)⟩

/-- Reparameterize the entire right leg and each entire refinement,
    preserving the original left leg and its mark. -/
def restrictRanked (X Y : C.Obj) : Functor (category T weak X Y) (category U weak X Y) where
  obj := restrictRoof weak σ
  map := restrictRefinement weak σ
  map_id X := Refinement.ext (σ.constant X.apex)
  map_comp f g := Refinement.ext (σ.cube_then f.value g.value)

private def restrictOrdinaryRoof (roof : Cocycle weak X (T.power.obj Y)) : Cocycle weak X (U.power.obj Y) :=
  ⟨roof.apex, roof.left, C.thenDo roof.right (σ.component Y), roof.cover⟩

/-- For ordinary refinements only the entire right endpoint changes. -/
def restrictOrdinary (X Y : C.Obj) : Functor (Cocycle.category weak X (T.power.obj Y))
    (Cocycle.category weak X (U.power.obj Y)) where
  obj := restrictOrdinaryRoof weak σ
  map {_first next} f :=
    ⟨f.value, f.left, (C.assoc f.value next.right (σ.component Y)).symm.trans
      (congrArg (fun move => C.thenDo move (σ.component Y)) f.right)⟩
  map_id _ := Cocycle.Refinement.ext weak rfl
  map_comp _ _ := Cocycle.Refinement.ext weak rfl

variable (keepsNext : ∀ {X Y} (f : C.Hom X Y), weak f → weak (U.power.map f))

private abbrev smallCone (roof : Roof T weak X Y) := cone U weak hyper keepsNext (restrictRoof weak σ roof)

private theorem restrict_square (roof : Roof T weak X Y) :
    C.thenDo (cone T weak hyper keeps roof).left (U.constant X) =
      C.thenDo (σ.cube (cone T weak hyper keeps roof).right) (U.power.map roof.left) :=
  let p := cone T weak hyper keeps roof
  (congrArg (C.thenDo p.left) (σ.constant X).symm).trans
    ((C.assoc p.left (T.constant X) (σ.component X)).symm.trans
      ((congrArg (fun map => C.thenDo map (σ.component X)) p.square).trans (σ.cube_post p.right roof.left)))

private def restrictionMap (roof : Roof T weak X Y) :
    C.Hom (cone T weak hyper keeps roof).apex (smallCone weak hyper σ keepsNext roof).apex :=
  (smallCone weak hyper σ keepsNext roof).lift (cone T weak hyper keeps roof).left
    (σ.cube (cone T weak hyper keeps roof).right) (restrict_square weak hyper keeps σ roof)

private theorem restriction_left (roof : Roof T weak X Y) :
    C.thenDo (restrictionMap weak hyper keeps σ keepsNext roof) (smallCone weak hyper σ keepsNext roof).left =
      (cone T weak hyper keeps roof).left :=
  (smallCone weak hyper σ keepsNext roof).lift_left _ _ (restrict_square weak hyper keeps σ roof)

private theorem restriction_right (roof : Roof T weak X Y) :
    C.thenDo (restrictionMap weak hyper keeps σ keepsNext roof) (smallCone weak hyper σ keepsNext roof).right =
      σ.cube (cone T weak hyper keeps roof).right :=
  (smallCone weak hyper σ keepsNext roof).lift_right _ _ (restrict_square weak hyper keeps σ roof)

/-- The marked relative cotensor replacement is natural for cube
    substitutions by a strict comparison of its two pullback apexes. -/
def replacementRestriction (X Y : C.Obj) : Transformation
    ((replacement T weak hyper keeps X Y).comp (restrictOrdinary weak σ X Y))
    ((restrictRanked weak σ X Y).comp (replacement U weak hyper keepsNext X Y)) where
  component r :=
    ⟨restrictionMap weak hyper keeps σ keepsNext r, restriction_left weak hyper keeps σ keepsNext r,
      (prethen _ _ _).trans
        ((congrArg (fun move => thenCube U move (σ.cube r.right)) (restriction_right weak hyper keeps σ keepsNext r)).trans
          (σ.cube_then (cone T weak hyper keeps r).right r.right).symm)⟩
  natural {first next} f := by
    let reduced := restrictRefinement weak σ f
    let a := witness (hyper := hyper) (keeps := keeps) f
    let b := witness (hyper := hyper) (keeps := keepsNext) reduced
    let restrictFirst := restrictionMap weak hyper keeps σ keepsNext first
    let restrictNext := restrictionMap weak hyper keeps σ keepsNext next
    let target := smallCone weak hyper σ keepsNext next
    apply Cocycle.Refinement.ext weak
    apply pullback_ext target
    · exact ((C.assoc a restrictNext target.left).trans
        ((congrArg (C.thenDo a) (restriction_left weak hyper keeps σ keepsNext next)).trans (witness_left f))).trans
        ((C.assoc restrictFirst b target.left).trans
          ((congrArg (C.thenDo restrictFirst) (witness_left reduced)).trans
            (restriction_left weak hyper keeps σ keepsNext first))).symm
    · have old : C.thenDo (C.thenDo a restrictNext) target.right = σ.cube (thenCube T (cone T weak hyper keeps first).right f.value) :=
        (C.assoc a restrictNext target.right).trans
          ((congrArg (C.thenDo a) (restriction_right weak hyper keeps σ keepsNext next)).trans
            ((C.assoc a ((cone T weak hyper keeps next).right) (σ.component next.apex)).symm.trans
              (congrArg σ.cube (witness_right f))))
      have new : C.thenDo (C.thenDo restrictFirst b) target.right = σ.cube (thenCube T (cone T weak hyper keeps first).right f.value) :=
        (C.assoc restrictFirst b target.right).trans
          ((congrArg (C.thenDo restrictFirst) (witness_right reduced)).trans
            ((prethen _ _ _).trans
              ((congrArg (fun move => thenCube U move (σ.cube f.value)) (restriction_right weak hyper keeps σ keepsNext first)).trans
                (σ.cube_then _ _).symm)))
      exact old.trans new.symm

/-- The whole evaluation curve commutes with the substitution comparison. -/
theorem evaluationRestriction (roof : Roof T weak X Y) :
    thenCube U (constantCube U (restrictionMap weak hyper keeps σ keepsNext roof))
      (smallCone weak hyper σ keepsNext roof).right = σ.cube (cone T weak hyper keeps roof).right :=
  (constant_then U _ _).trans (restriction_right weak hyper keeps σ keepsNext roof)

/-- The constant endpoint commutes strictly with the substitution comparison. -/
theorem constantRestriction (roof : Roof T weak X Y) :
    C.thenDo (cap T weak hyper keeps roof) (restrictionMap weak hyper keeps σ keepsNext roof) =
      cap U weak hyper keepsNext (restrictRoof weak σ roof) := by
  let old := cone T weak hyper keeps roof
  let target := smallCone weak hyper σ keepsNext roof
  let first := cap T weak hyper keeps roof
  let after := restrictionMap weak hyper keeps σ keepsNext roof
  apply pullback_ext target
  · exact ((C.assoc first after target.left).trans
      ((congrArg (C.thenDo first) (restriction_left weak hyper keeps σ keepsNext roof)).trans
        (cap_left T weak hyper keeps roof))).trans (cap_left U weak hyper keepsNext (restrictRoof weak σ roof)).symm
  · exact ((C.assoc first after target.right).trans
      ((congrArg (C.thenDo first) (restriction_right weak hyper keeps σ keepsNext roof)).trans
        ((C.assoc first old.right (σ.component roof.apex)).symm.trans
          ((congrArg σ.cube (cap_right T weak hyper keeps roof)).trans (σ.constant roof.apex))))).trans
            (cap_right U weak hyper keepsNext (restrictRoof weak σ roof)).symm

end RestrictRank

end NatCubical.Glue.Sections.SignatureRankedRoofComparison
