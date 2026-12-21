import CubicalSignatureLocalizedRoofRefinements
import CubicalSignatureMarkedComma

namespace NatCubical.Glue.Sections.SignatureNativePullbackDescent

open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open OperationalHypercovers (Pullback HypercoverSystem)
open RoofLocalization (Functor)
open GuardedCarrierReflection
open SignatureLocalizedRoofRefinements (StrictLift)

universe u v x y

section Retag

variable {C : SortCategory.{x,y}} {X Y Z : C.Obj} {a : C.Hom X Z} {b : C.Hom Y Z}
  (cone : Pullback a b) {A : C.Obj} (same : cone.apex = A)

private theorem cast_composite {T P P' U : C.Obj} (reads : P = P')
    (p : C.Hom T P) (q : C.Hom P U) :
    C.thenDo (MarkedComma.castArrow rfl reads p) (MarkedComma.castArrow reads rfl q) =
      C.thenDo p q := by
  cases reads
  rfl

private theorem cast_roundtrip {T P P' : C.Obj} (reads : P = P') (p : C.Hom T P') :
    MarkedComma.castArrow rfl reads (MarkedComma.castArrow rfl reads.symm p) = p := by
  cases reads
  rfl

private theorem cast_square {P P' : C.Obj} (reads : P = P')
    (p : C.Hom P X) (q : C.Hom P Y) (square : C.thenDo p a = C.thenDo q b) :
    C.thenDo (MarkedComma.castArrow reads rfl p) a =
      C.thenDo (MarkedComma.castArrow reads rfl q) b := by
  cases reads
  exact square

/-- Reidentify the apex without changing either leg or the universal lift. -/
def retag : Pullback a b where
  apex := A
  left := MarkedComma.castArrow same rfl cone.left
  right := MarkedComma.castArrow same rfl cone.right
  square := cast_square same cone.left cone.right cone.square
  lift p q commutes := MarkedComma.castArrow rfl same (cone.lift p q commutes)
  lift_left p q commutes := (cast_composite same _ _).trans (cone.lift_left p q commutes)
  lift_right p q commutes := (cast_composite same _ _).trans (cone.lift_right p q commutes)
  unique p q commutes candidate leftEq rightEq := by
    let before := MarkedComma.castArrow rfl same.symm candidate
    have first := (cast_composite same before cone.left).symm.trans
      ((congrArg (fun map => C.thenDo map (MarkedComma.castArrow same rfl cone.left))
        (cast_roundtrip same candidate)).trans leftEq)
    have next := (cast_composite same before cone.right).symm.trans
      ((congrArg (fun map => C.thenDo map (MarkedComma.castArrow same rfl cone.right))
        (cast_roundtrip same candidate)).trans rightEq)
    exact (cast_roundtrip same candidate).symm.trans
      (congrArg (MarkedComma.castArrow rfl same) (cone.unique p q commutes before first next))

end Retag

section Descend

variable {S : SortCategory.{u,v}} {C : SortCategory.{x,y}}
  (present : Functor S C) (strict : StrictLift present)
  {X Y Z : S.Obj} (a : S.Hom X Z) (b : S.Hom Y Z)
  (cone : Pullback (present.map a) (present.map b)) {apex : S.Obj} (reads : cone.apex = present.obj apex)

private abbrev imageCone := retag cone reads

include strict in
private theorem reflect {A B : S.Obj} {f g : S.Hom A B} (same : present.map f = present.map g) : f = g :=
  (strict.recovers f).symm.trans ((congrArg strict.lift same).trans (strict.recovers g))

private theorem image_square {T : S.Obj} (p : S.Hom T X) (q : S.Hom T Y)
    (same : S.thenDo p a = S.thenDo q b) :
    C.thenDo (present.map p) (present.map a) = C.thenDo (present.map q) (present.map b) :=
  (present.map_comp p a).symm.trans ((congrArg present.map same).trans (present.map_comp q b))

private theorem comp_reads {A B T : C.Obj} {p p' : C.Hom A B} {q q' : C.Hom B T}
    (first : p = p') (next : q = q') : C.thenDo p q = C.thenDo p' q' :=
  (congrArg (fun map => C.thenDo map q) first).trans (congrArg (C.thenDo p') next)

private abbrev image_lift {T : S.Obj} (p : S.Hom T X) (q : S.Hom T Y)
    (same : S.thenDo p a = S.thenDo q b) :=
  (imageCone present a b cone reads).lift (present.map p) (present.map q) (image_square present a b p q same)

/-- A fully faithful strict presentation reflects a pullback whose
    actual apex has a chosen preimage. -/
def pullback : Pullback a b where
  apex := apex
  left := strict.lift (imageCone present a b cone reads).left
  right := strict.lift (imageCone present a b cone reads).right
  square := reflect present strict ((present.map_comp _ _).trans
    ((congrArg (fun p => C.thenDo p (present.map a)) (strict.reads _)).trans
      ((imageCone present a b cone reads).square.trans
        ((congrArg (fun q => C.thenDo q (present.map b)) (strict.reads _)).symm.trans
          (present.map_comp _ _).symm))))
  lift p q same := strict.lift (image_lift present a b cone reads p q same)
  lift_left p q same := reflect present strict ((present.map_comp _ _).trans
    ((comp_reads (strict.reads _) (strict.reads _)).trans
      ((imageCone present a b cone reads).lift_left _ _ (image_square present a b p q same))))
  lift_right p q same := reflect present strict ((present.map_comp _ _).trans
    ((comp_reads (strict.reads _) (strict.reads _)).trans
      ((imageCone present a b cone reads).lift_right _ _ (image_square present a b p q same))))
  unique p q same candidate leftEq rightEq := by
    apply reflect present strict
    let chosen := imageCone present a b cone reads
    have first : C.thenDo (present.map candidate) chosen.left = present.map p :=
      (congrArg (C.thenDo (present.map candidate)) (strict.reads _)).symm.trans
        ((present.map_comp _ _).symm.trans (congrArg present.map leftEq))
    have next : C.thenDo (present.map candidate) chosen.right = present.map q :=
      (congrArg (C.thenDo (present.map candidate)) (strict.reads _)).symm.trans
        ((present.map_comp _ _).symm.trans (congrArg present.map rightEq))
    exact (chosen.unique _ _ (image_square present a b p q same) _ first next).trans (strict.reads _).symm

theorem left_reads : present.map (pullback present strict a b cone reads).left = (retag cone reads).left :=
  strict.reads _

theorem right_reads : present.map (pullback present strict a b cone reads).right = (retag cone reads).right :=
  strict.reads _

theorem lift_reads {T : S.Obj} (p : S.Hom T X) (q : S.Hom T Y)
    (same : S.thenDo p a = S.thenDo q b) :
    present.map ((pullback present strict a b cone reads).lift p q same) =
      (retag cone reads).lift (present.map p) (present.map q) (image_square present a b p q same) :=
  strict.reads _

variable (property : ∀ {A B : C.Obj}, C.Hom A B → Prop)

/-- A property of the original geometric left leg transfers to the
    descended left leg, including a marking or a preservation law. -/
theorem left_property (holds : property cone.left) :
    property (present.map (pullback present strict a b cone reads).left) := by
  rw [left_reads]
  change property (MarkedComma.castArrow reads rfl cone.left)
  generalize (present.obj apex) = target at reads ⊢
  cases reads
  exact holds

theorem right_property (holds : property cone.right) :
    property (present.map (pullback present strict a b cone reads).right) := by
  rw [right_reads]
  change property (MarkedComma.castArrow reads rfl cone.right)
  generalize (present.obj apex) = target at reads ⊢
  cases reads
  exact holds

theorem lift_property {T : S.Obj} (p : S.Hom T X) (q : S.Hom T Y) (same : S.thenDo p a = S.thenDo q b)
    (holds : property (cone.lift (present.map p) (present.map q) (image_square present a b p q same))) :
    property (present.map ((pullback present strict a b cone reads).lift p q same)) := by
  rw [lift_reads]
  change property (MarkedComma.castArrow rfl reads (cone.lift _ _ (image_square present a b p q same)))
  generalize (present.obj apex) = target at reads ⊢
  cases reads
  exact holds

end Descend

section Restrict

variable {S : SortCategory.{u,v}} (keeps : ∀ {A B : S.Obj}, S.Hom A B → Prop)
  (identities : ∀ A, keeps (S.id A))
  (composition : ∀ {A B T : S.Obj} {f : S.Hom A B} {g : S.Hom B T},
    keeps f → keeps g → keeps (S.thenDo f g))

/-- The wide subcategory of arrows satisfying a composition law. -/
def restricted : SortCategory.{u,v} where
  Obj := S.Obj
  Hom A B := { f : S.Hom A B // keeps f }
  id A := ⟨S.id A, identities A⟩
  thenDo f g := ⟨S.thenDo f.val g.val, composition f.property g.property⟩
  id_then f := Subtype.ext (S.id_then f.val)
  then_id f := Subtype.ext (S.then_id f.val)
  assoc f g h := Subtype.ext (S.assoc f.val g.val h.val)

def forget : Functor (restricted keeps identities (@composition)) S where
  obj A := A
  map f := f.val
  map_id _ := rfl
  map_comp _ _ := rfl

variable {X Y Z : S.Obj} (a : (restricted keeps identities (@composition)).Hom X Z)
  (b : (restricted keeps identities (@composition)).Hom Y Z)
  (cone : Pullback a.val b.val) (keepsLeft : keeps cone.left) (keepsRight : keeps cone.right)
  (keepsLift : ∀ {A : S.Obj} (p : S.Hom A X) (q : S.Hom A Y) (same : S.thenDo p a.val = S.thenDo q b.val),
    keeps p → keeps q → keeps (cone.lift p q same))

/-- The same strict pullback in the restricted category, when its two
    projections and the universal comparisons obey the law. -/
def restrictPullback : Pullback (D := restricted keeps identities (@composition)) a b where
  apex := cone.apex
  left := ⟨cone.left, keepsLeft⟩
  right := ⟨cone.right, keepsRight⟩
  square := Subtype.ext cone.square
  lift p q commutes :=
    let same := congrArg Subtype.val commutes
    ⟨cone.lift p.val q.val same, keepsLift p.val q.val same p.property q.property⟩
  lift_left p q same := Subtype.ext (cone.lift_left p.val q.val (congrArg Subtype.val same))
  lift_right p q same := Subtype.ext (cone.lift_right p.val q.val (congrArg Subtype.val same))
  unique p q same other first next :=
    Subtype.ext (cone.unique p.val q.val (congrArg Subtype.val same) other.val
      (congrArg Subtype.val first) (congrArg Subtype.val next))

end Restrict

section Hypercovers

variable {S : SortCategory.{u,v}} {C : SortCategory.{x,y}} (present : Functor S C)
  (mark : ∀ {A B : S.Obj}, S.Hom A B → Prop)
  (ambientMark : ∀ {A B : C.Obj}, C.Hom A B → Prop)
  (system : HypercoverSystem (D := C) ambientMark)
  (agrees : ∀ {A B : S.Obj} (f : S.Hom A B), ambientMark (present.map f) ↔ mark f)
  (pull : ∀ {A B T : S.Obj} (f : S.Hom A T) (g : S.Hom B T), mark g → { cone : Pullback f g // mark cone.left })

/-- Transfer the hypercover axioms when the restricted category has
    the required marked pullbacks. -/
def hypercovers : HypercoverSystem (D := S) mark where
  identities A := (agrees (S.id A)).mp ((congrArg ambientMark (present.map_id A)).mpr (system.identities (present.obj A)))
  composition {_ _ _} {f g} first next := (agrees (S.thenDo f g)).mp
    ((congrArg ambientMark (present.map_comp f g)).mpr (system.composition ((agrees f).mpr first) ((agrees g).mpr next)))
  isomorphisms {_ _} {f} inverse := by
    obtain ⟨chosen⟩ := inverse
    exact (agrees f).mp (system.isomorphisms ⟨mapInverse present chosen⟩)
  baseChange := pull

end Hypercovers

end NatCubical.Glue.Sections.SignatureNativePullbackDescent
