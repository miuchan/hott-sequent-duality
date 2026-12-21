import CubicalSignatureQuillenDoubleNerve
import CubicalSignatureMarkedComma
import CubicalSignatureCocycleNerveInitiality

namespace NatCubical.Glue.Sections.SignatureQuillenDoubleNerve

open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Transformation)
open SignatureCocycleNerveInitiality (Contraction constant)
open GuardedCarrierReflection
open RoofNerves

universe u v w x

variable {A : SortCategory.{u,v}} {B : SortCategory.{w,x}}

section Over

variable (target : B.Obj)

structure OverObject where
  model : B.Obj
  route : B.Hom model target

def overCategory : SortCategory where
  Obj := OverObject target
  Hom first next := {f : B.Hom first.model next.model // B.thenDo f next.route = first.route}
  id object := ⟨B.id object.model, B.id_then object.route⟩
  thenDo first next := ⟨B.thenDo first.val next.val,
    (B.assoc _ _ _).trans ((congrArg (B.thenDo first.val) next.property).trans first.property)⟩
  id_then f := Subtype.ext (B.id_then f.val)
  then_id f := Subtype.ext (B.then_id f.val)
  assoc f g h := Subtype.ext (B.assoc f.val g.val h.val)

def overForget : Functor (overCategory target) B where
  obj object := object.model
  map f := f.val
  map_id _ := rfl
  map_comp _ _ := rfl

def overTerminal : (overCategory target).Obj := ⟨target, B.id target⟩

def overContraction : Contraction (overCategory target) :=
  ⟨overTerminal target, .step (Nerve.transformationHomotopy {
    component object := ⟨object.route, B.then_id object.route⟩
    natural {first _next} f := Subtype.ext (f.property.trans (B.then_id first.route).symm) })⟩

end Over

variable {F : Functor A B} {p q p' q' : Nat}

/- The two strict fibres are written using their varying chain. Their
   conversion to the literal subtype fibres is exact. -/

abbrev BaseFibre (F : Functor A B) (base : Nerve.Simplex B p) (q : Nat) :=
  Σ source : Nerve.Simplex A q, B.Hom (base.obj (Fin.last p)) (F.obj (source.obj 0))

abbrev SourceFibre (F : Functor A B) (source : Nerve.Simplex A q) (p : Nat) :=
  Σ base : Nerve.Simplex B p, B.Hom (base.obj (Fin.last p)) (F.obj (source.obj 0))

namespace BaseFibre

variable {base : Nerve.Simplex B p} (fibre : BaseFibre F base q)

def pack : {simplex : Resolution F p q // simplex.base = base} := ⟨⟨base, fibre.1, fibre.2⟩, rfl⟩

def unpack (point : {simplex : Resolution F p q // simplex.base = base}) : BaseFibre F base q := by
  rcases point with ⟨⟨earlier, source, route⟩, same⟩
  change earlier = base at same
  cases same
  exact ⟨source, route⟩

theorem unpack_pack : unpack (pack fibre) = fibre := by cases fibre; rfl

theorem pack_unpack (point : {simplex : Resolution F p q // simplex.base = base}) : pack (unpack point) = point := by
  rcases point with ⟨⟨earlier, source, route⟩, same⟩
  change earlier = base at same
  cases same
  rfl

def restrict (shape : Nerve.OrdinalMap q' q) : BaseFibre F base q' :=
  let moved := restrictSource (pack fibre).val shape
  ⟨moved.source, moved.route⟩

theorem pack_restrict (shape : Nerve.OrdinalMap q' q) :
    (pack (restrict fibre shape)).val = restrictSource (pack fibre).val shape := rfl

abbrev Under := MarkedComma.category F (base.obj (Fin.last p))

private def underForget : Functor (Under (F := F) (base := base)) A where
  obj object := object.model
  map f := f.val
  map_id _ := rfl
  map_comp _ _ := rfl

private def route (i : Fin (q+1)) : B.Hom (base.obj (Fin.last p)) (F.obj (fibre.1.obj i)) :=
  B.thenDo fibre.2 (F.map (edge fibre.1 (Nat.zero_le i.val)))

private theorem route_maps {i j : Fin (q+1)} (f : (Nerve.ordinal q).Hom i j) :
    B.thenDo (route fibre i) (F.map (fibre.1.map f)) = route fibre j :=
  (B.assoc _ _ _).trans (congrArg (B.thenDo fibre.2)
    ((F.map_comp _ _).symm.trans (congrArg F.map (edge_comp fibre.1 (Nat.zero_le i.val) f.down))))

/-- A fixed base chain leaves the exact nerve of its terminal vertex's
    under-comma category. The initial route determines all other routes. -/
def toComma : Nerve.Simplex (Under (F := F) (base := base)) q where
  obj i := ⟨fibre.1.obj i, route fibre i⟩
  map f := ⟨fibre.1.map f, route_maps fibre f⟩
  map_id i := Subtype.ext (fibre.1.map_id i)
  map_comp f g := Subtype.ext (fibre.1.map_comp f g)

def fromComma (simplex : Nerve.Simplex (Under (F := F) (base := base)) q) : BaseFibre F base q :=
  ⟨Nerve.map underForget simplex, (simplex.obj 0).route⟩

private theorem route_zero : route fibre 0 = fibre.2 :=
  (congrArg (B.thenDo fibre.2) ((congrArg F.map (edge_id fibre.1 0)).trans (F.map_id _))).trans (B.then_id _)

theorem from_to : fromComma (toComma fibre) = fibre := Sigma.ext rfl (heq_of_eq (route_zero fibre))

private theorem object_eq {first next : (Under (F := F) (base := base)).Obj}
    (model : first.model = next.model) (route : HEq first.route next.route) : first = next := by
  cases first
  cases next
  cases model
  cases route
  rfl

private theorem arrow_heq {first next first' next' : (Under (F := F) (base := base)).Obj}
    (left : first = first') (right : next = next')
    {one : (Under (F := F) (base := base)).Hom first next} {two : (Under (F := F) (base := base)).Hom first' next'}
    (value : HEq one.val two.val) : HEq one two := by
  cases left
  cases right
  exact heq_of_eq (Subtype.ext (eq_of_heq value))

theorem to_from (simplex : Nerve.Simplex (Under (F := F) (base := base)) q) : toComma (fromComma simplex) = simplex := by
  have objects (i : Fin (q+1)) : (toComma (fromComma simplex)).obj i = simplex.obj i :=
    object_eq rfl (heq_of_eq (simplex.map (⟨Nat.zero_le i.val⟩ : (Nerve.ordinal q).Hom 0 i)).property)
  exact Functor.ext_pointwise objects (fun {i j} _ => arrow_heq (objects i) (objects j) HEq.rfl)

theorem to_restrict (shape : Nerve.OrdinalMap q' q) :
    toComma (restrict fibre shape) = Nerve.restrict (toComma fibre) shape := by
  have objects (i : Fin (q'+1)) : (toComma (restrict fibre shape)).obj i = (Nerve.restrict (toComma fibre) shape).obj i := by
    refine object_eq (first := (toComma (restrict fibre shape)).obj i) (next := (Nerve.restrict (toComma fibre) shape).obj i) rfl ?_
    apply heq_of_eq
    exact (B.assoc _ _ _).trans (congrArg (B.thenDo fibre.2)
      ((F.map_comp _ _).symm.trans (congrArg F.map (edge_comp fibre.1
        (Nat.zero_le (shape.value 0).val) (shape.mono (Nat.zero_le i.val))))))
  exact Functor.ext_pointwise objects (fun {i j} _ => arrow_heq (objects i) (objects j) HEq.rfl)

theorem from_restrict (simplex : Nerve.Simplex (Under (F := F) (base := base)) q) (shape : Nerve.OrdinalMap q' q) :
    fromComma (Nerve.restrict simplex shape) = restrict (fromComma simplex) shape := by
  have comparison := (to_restrict (fromComma simplex) shape).trans (congrArg (fun value => Nerve.restrict value shape) (to_from simplex))
  exact (congrArg fromComma comparison).symm.trans (from_to (restrict (fromComma simplex) shape))

end BaseFibre

namespace SourceFibre

variable {source : Nerve.Simplex A q} (fibre : SourceFibre F source p)

def pack : {simplex : Resolution F p q // simplex.source = source} := ⟨⟨fibre.1, source, fibre.2⟩, rfl⟩

def unpack (point : {simplex : Resolution F p q // simplex.source = source}) : SourceFibre F source p := by
  rcases point with ⟨⟨base, earlier, route⟩, same⟩
  change earlier = source at same
  cases same
  exact ⟨base, route⟩

theorem unpack_pack : unpack (pack fibre) = fibre := by cases fibre; rfl

theorem pack_unpack (point : {simplex : Resolution F p q // simplex.source = source}) : pack (unpack point) = point := by
  rcases point with ⟨⟨base, earlier, route⟩, same⟩
  change earlier = source at same
  cases same
  rfl

def restrict (shape : Nerve.OrdinalMap p' p) : SourceFibre F source p' :=
  let moved := restrictBase (pack fibre).val shape
  ⟨moved.base, moved.route⟩

theorem pack_restrict (shape : Nerve.OrdinalMap p' p) :
    (pack (restrict fibre shape)).val = restrictBase (pack fibre).val shape := rfl

abbrev target := F.obj (source.obj 0)

private def route (i : Fin (p+1)) : B.Hom (fibre.1.obj i) (target (F := F) (source := source)) :=
  B.thenDo (edge fibre.1 (Nat.le_of_lt_succ i.isLt)) fibre.2

private theorem route_maps {i j : Fin (p+1)} (f : (Nerve.ordinal p).Hom i j) :
    B.thenDo (fibre.1.map f) (route fibre j) = route fibre i :=
  (B.assoc _ _ _).symm.trans
    (congrArg (B.thenDo · fibre.2) (edge_comp fibre.1 f.down (Nat.le_of_lt_succ j.isLt)))

/-- A fixed source chain leaves the exact nerve of the overcategory of
    its first vertex's image. The last route determines all earlier ones. -/
def toOver : Nerve.Simplex (overCategory (target (F := F) (source := source))) p where
  obj i := ⟨fibre.1.obj i, route fibre i⟩
  map f := ⟨fibre.1.map f, route_maps fibre f⟩
  map_id i := Subtype.ext (fibre.1.map_id i)
  map_comp f g := Subtype.ext (fibre.1.map_comp f g)

def fromOver (simplex : Nerve.Simplex (overCategory (target (F := F) (source := source))) p) : SourceFibre F source p :=
  ⟨Nerve.map (overForget _) simplex, (simplex.obj (Fin.last p)).route⟩

private theorem route_last : route fibre (Fin.last p) = fibre.2 :=
  (congrArg (B.thenDo · fibre.2) (edge_id fibre.1 (Fin.last p))).trans (B.id_then _)

theorem from_to : fromOver (toOver fibre) = fibre := Sigma.ext rfl (heq_of_eq (route_last fibre))

private theorem object_eq {first next : OverObject (target (F := F) (source := source))}
    (model : first.model = next.model) (route : HEq first.route next.route) : first = next := by
  cases first
  cases next
  cases model
  cases route
  rfl

private theorem arrow_heq {first next first' next' : OverObject (target (F := F) (source := source))}
    (left : first = first') (right : next = next')
    {one : (overCategory _).Hom first next} {two : (overCategory _).Hom first' next'}
    (value : HEq one.val two.val) : HEq one two := by
  cases left
  cases right
  exact heq_of_eq (Subtype.ext (eq_of_heq value))

theorem to_from (simplex : Nerve.Simplex (overCategory (target (F := F) (source := source))) p) : toOver (fromOver simplex) = simplex := by
  have objects (i : Fin (p+1)) : (toOver (fromOver simplex)).obj i = simplex.obj i :=
    object_eq rfl (heq_of_eq (simplex.map (⟨Nat.le_of_lt_succ i.isLt⟩ : (Nerve.ordinal p).Hom i (Fin.last p))).property)
  exact Functor.ext_pointwise objects (fun {i j} _ => arrow_heq (objects i) (objects j) HEq.rfl)

theorem to_restrict (shape : Nerve.OrdinalMap p' p) :
    toOver (restrict fibre shape) = Nerve.restrict (toOver fibre) shape := by
  have objects (i : Fin (p'+1)) : (toOver (restrict fibre shape)).obj i = (Nerve.restrict (toOver fibre) shape).obj i := by
    refine object_eq (first := (toOver (restrict fibre shape)).obj i) (next := (Nerve.restrict (toOver fibre) shape).obj i) rfl ?_
    apply heq_of_eq
    exact (B.assoc _ _ _).symm.trans (congrArg (B.thenDo · fibre.2)
      (edge_comp fibre.1 (shape.mono (Nat.le_of_lt_succ i.isLt)) (Nat.le_of_lt_succ (shape.value (Fin.last p')).isLt)))
  exact Functor.ext_pointwise objects (fun {i j} _ => arrow_heq (objects i) (objects j) HEq.rfl)

theorem from_restrict (simplex : Nerve.Simplex (overCategory (target (F := F) (source := source))) p)
    (shape : Nerve.OrdinalMap p' p) : fromOver (Nerve.restrict simplex shape) = restrict (fromOver simplex) shape := by
  have comparison := (to_restrict (fromOver simplex) shape).trans (congrArg (fun value => Nerve.restrict value shape) (to_from simplex))
  exact (congrArg fromOver comparison).symm.trans (from_to (restrict (fromOver simplex) shape))

end SourceFibre

end NatCubical.Glue.Sections.SignatureQuillenDoubleNerve
