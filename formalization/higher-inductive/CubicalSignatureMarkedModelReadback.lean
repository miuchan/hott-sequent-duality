import CubicalSignatureMarkedRestrictionComparison
import CubicalSignatureMarkedComma

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.GuardedCarrierReflection.ModelReadback

open PrincipalMatching (SortCategory)
open RoofLocalization (Functor Transformation Inverse)
open RoofNerves

universe x y z
noncomputable section

private theorem congrPair {A : Sort x} {B : Sort y} {C : Sort z} (f : A → B → C) {a a' : A} {b b' : B}
    (left : a = a') (right : b = b') : f a b = f a' b' := by
  cases left
  cases right
  rfl

section Cast

variable {C : SortCategory.{x,y}} {a b c a' b' c' : C.Obj}

private abbrev cast (source : a = a') (target : b = b') (f : C.Hom a b) :=
  MarkedComma.castArrow (A := C) source target f

private theorem cast_id (same : a = a') : cast same same (C.id a) = C.id a' := by
  cases same
  rfl

private theorem cast_comp (first : C.Hom a b) (next : C.Hom b c)
    (source : a = a') (middle : b = b') (target : c = c') :
    cast source target (C.thenDo first next) = C.thenDo (cast source middle first) (cast middle target next) := by
  cases source
  cases middle
  cases target
  rfl

private abbrev up (same : a' = a) := cast rfl same.symm (C.id a)
private abbrev down (same : a' = a) := cast same.symm rfl (C.id a)

private theorem up_natural (source : a' = a) (target : b' = b) (f : C.Hom a b) :
    C.thenDo f (up target) = C.thenDo (up source) (cast source.symm target.symm f) := by
  cases source
  cases target
  exact (C.then_id _).trans (C.id_then _).symm

private theorem down_natural (source : a' = a) (target : b' = b) (f : C.Hom a b) :
    C.thenDo (cast source.symm target.symm f) (down target) = C.thenDo (down source) f := by
  cases source
  cases target
  exact (C.then_id _).trans (C.id_then _).symm

private theorem up_down (same : a' = a) : C.thenDo (up same) (down same) = C.id a := by
  cases same
  exact C.id_then _

private theorem down_up (same : a' = a) : C.thenDo (down same) (up same) = C.id a' := by
  cases same
  exact C.id_then _

private theorem cast_marked (mark : ∀ {X Y}, C.Hom X Y → Prop)
    (source : a = a') (target : b = b') (f : C.Hom a b) :
    mark (cast source target f) ↔ mark f := by
  cases source
  cases target
  rfl

end Cast

/-- A fully faithful readback with one chosen realization of each object. -/
structure Readback (G : SortCategory.{x,y}) (N : SortCategory.{x,y}) where
  read : Functor N G
  write : G.Obj → N.Obj
  roundtrip : ∀ X, read.obj (write X) = X
  lift : ∀ {X Y}, G.Hom (read.obj X) (read.obj Y) → N.Hom X Y
  read_lift : ∀ {X Y} (f : G.Hom (read.obj X) (read.obj Y)), read.map (lift f) = f
  lift_read : ∀ {X Y} (f : N.Hom X Y), lift (read.map f) = f

section Readback
variable {G N : SortCategory.{x,y}} (packet : Readback G N)

private theorem faithful {X Y : N.Obj} {f g : N.Hom X Y}
    (same : (packet.read).map f = (packet.read).map g) : f = g :=
  (packet.lift_read f).symm.trans
    ((congrArg (packet.lift) same).trans (packet.lift_read g))

private abbrev comparison (X : G.Obj) := packet.roundtrip X

private abbrev retag {X Y : G.Obj} (m : G.Hom X Y) :=
  cast (comparison packet X).symm (comparison packet Y).symm m

/-- The actual reading and writing of complete circles preserve strict
    equality of the two original model maps. -/
private def realize : Functor G N where
  obj := packet.write
  map f := packet.lift (retag packet f)
  map_id X := faithful packet
    ((packet.read_lift (retag packet (G.id X))).trans
      ((cast_id (comparison packet X).symm).trans ((packet.read).map_id _).symm))
  map_comp f g := faithful packet
    ((packet.read_lift (retag packet (G.thenDo f g))).trans
      ((cast_comp f g _ _ _).trans
        ((congrPair G.thenDo (packet.read_lift (retag packet f)).symm
          (packet.read_lift (retag packet g)).symm).trans
          ((packet.read).map_comp _ _).symm)))

private theorem forget_realize {X Y : G.Obj} (f : G.Hom X Y) :
    ((realize packet).comp (packet.read)).map f = retag packet f :=
  packet.read_lift _

private def unit : Transformation (Nerve.identity G) ((realize packet).comp (packet.read)) where
  component X := up (comparison packet X)
  natural {X Y} f := (up_natural (comparison packet X) (comparison packet Y) f).trans
    (congrArg (G.thenDo (up (comparison packet X))) (forget_realize packet f).symm)

private def unitInverse (X : G.Obj) : Inverse ((unit packet).component X) :=
  ⟨down (comparison packet X), up_down (comparison packet X), down_up (comparison packet X)⟩

private abbrev checkedComparison (X : N.Obj) :=
  comparison packet (packet.read.obj X)

private def evaluateAt (X : N.Obj) :
    N.Hom (packet.write (packet.read.obj X)) X :=
  packet.lift (down (checkedComparison packet X))

private def evaluate : Transformation ((packet.read).comp (realize packet)) (Nerve.identity N) where
  component := evaluateAt packet
  natural {X Y} f := by
    let F := packet.read
    apply faithful packet
    exact (F.map_comp _ _).trans
      ((congrPair G.thenDo (forget_realize packet (F.map f))
        (packet.read_lift (down (checkedComparison packet Y)))).trans
        ((down_natural (checkedComparison packet X) (checkedComparison packet Y) (F.map f)).trans
          ((congrArg (fun map => G.thenDo map (F.map f))
            (packet.read_lift (down (checkedComparison packet X))).symm).trans
            (F.map_comp _ _).symm)))

private def evaluateInverse (X : N.Obj) : Inverse ((evaluate packet).component X) := by
  let outward := packet.lift (up (checkedComparison packet X))
  let F := packet.read
  refine ⟨outward, faithful packet ?_, faithful packet ?_⟩
  · exact (F.map_comp _ _).trans
      ((congrPair G.thenDo (packet.read_lift (down (checkedComparison packet X)))
        (packet.read_lift (up (checkedComparison packet X)))).trans
        ((down_up (checkedComparison packet X)).trans (F.map_id _).symm))
  · exact (F.map_comp _ _).trans
      ((congrPair G.thenDo (packet.read_lift (up (checkedComparison packet X)))
        (packet.read_lift (down (checkedComparison packet X)))).trans
        ((up_down (checkedComparison packet X)).trans (F.map_id _).symm))

/-- The checked identity continuation and the literal raw circle
    have inverse model functors up to natural isomorphism. -/
def equivalence : LocalizedEquivalence.Data G N where
  forward := realize packet
  backward := packet.read
  unit := unit packet
  counit := evaluate packet
  unitInverse := unitInverse packet
  counitInverse := evaluateInverse packet

private def idTrans (A : SortCategory.{x,y}) : Transformation (Nerve.identity A) (Nerve.identity A) where
  component := A.id
  natural f := (A.then_id f).trans (A.id_then f).symm

private def idInv (A : SortCategory.{x,y}) (X : A.Obj) : Inverse (A.id X) :=
  ⟨A.id X, A.id_then _, A.id_then _⟩

section Marks

variable (geom : ∀ {X Y}, G.Hom X Y → Prop) (native : ∀ {X Y}, N.Hom X Y → Prop)
  (compatible : ∀ {X Y} (f : N.Hom X Y), geom (packet.read.map f) ↔ native f)

include compatible in
theorem realization_mark {X Y : G.Obj} (f : G.Hom X Y) :
    native ((realize packet).map f) ↔ geom f :=
  (compatible ((realize packet).map f)).symm.trans
    ((Iff.of_eq (congrArg (fun arrow => geom arrow) (forget_realize packet f))).trans
      (cast_marked geom (comparison packet X).symm (comparison packet Y).symm f))

def localized :
    LocalizedEquivalence.Data (Localization.category geom) (Localization.category native) :=
  MarkedRestrictionComparison.equivalence geom native (realize packet) packet.read (Nerve.identity _)
    (fun f marked => (compatible f).2 marked)
    (unit packet) (idTrans _) (evaluate packet)
    (fun X => mapInverse (Localization.includeMaps geom) (unitInverse packet X))
    (fun X => mapInverse (Localization.includeMaps native) (idInv _ X))
    (fun X => mapInverse (Localization.includeMaps native) (evaluateInverse packet X))
    (fun _ {_ _} f marked => Localization.inverts native ((realize packet).map f)
      ((realization_mark packet geom native compatible f).2 marked))

end Marks
end Readback

end
end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.GuardedCarrierReflection.ModelReadback
