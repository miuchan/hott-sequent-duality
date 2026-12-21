import CubicalSignatureOperationalHypercovers

namespace NatCubical.Glue.Sections.SignatureIdentityTelescopeSectionRoofs

open PrincipalMatching PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open OperationalHypercovers (Pullback Cocycle)
open RoofLocalization (Functor)
open RoofNerves

universe u v

variable {D : SortCategory.{u,v}} {X : D.Obj}

/-- Each layer names the actual strict pullback of a telescope path
    display at its fixed boundary. The previous layers remain fixed. -/
inductive Tower (D : SortCategory.{u,v}) (X : D.Obj) :
    Nat → {T : D.Obj} → D.Hom T X → Type (max u v) where
  | root : Tower D X 0 (D.id X)
  | add {n : Nat} {T K P : D.Obj} {over : D.Hom T X}
      {boundary : D.Hom T K} {ends : D.Hom P K}
      (prior : Tower D X n over) (face : Pullback boundary ends) :
      Tower D X (n+1) (D.thenDo face.left over)

section Charts

variable {Z T : D.Obj} (cover : D.Hom Z X) (over : D.Hom T X)

abbrev Lifts := {map : D.Hom Z T // D.thenDo map over = cover}

/-- A full path tuple is presented independently of the arrow into
    the iterated pullback, with exact naming, reading and uniqueness. -/
structure Chart where
  Payload : Type v
  name : Payload → Lifts cover over
  read : Lifts cover over → Payload
  read_name : ∀ point, read (name point) = point
  name_read : ∀ map, name (read map) = map

namespace Chart

private theorem payload_ext {B A : Type v} {fits : B → A → Prop}
    {first next : (b : B) × {a : A // fits b a}}
    (base : first.1 = next.1) (value : first.2.val = next.2.val) : first = next := by
  rcases first with ⟨b, a, h⟩
  rcases next with ⟨b', a', h'⟩
  cases base
  cases value
  rfl

def root : Chart cover (D.id X) where
  Payload := PUnit
  name _ := ⟨cover, D.then_id cover⟩
  read _ := PUnit.unit
  read_name point := by cases point; rfl
  name_read map := Subtype.ext (map.property.symm.trans (D.then_id map.val))

variable {cover over}

def layer {K P : D.Obj} {boundary : D.Hom T K} {ends : D.Hom P K}
    (prior : Chart cover over) (face : Pullback boundary ends) :
    Chart cover (D.thenDo face.left over) where
  Payload := (previous : prior.Payload) ×
    {path : D.Hom Z P // D.thenDo (prior.name previous).val boundary = D.thenDo path ends}
  name point := ⟨face.lift (prior.name point.1).val point.2.val point.2.property,
    (D.assoc _ face.left over).symm.trans
      ((congrArg (fun move => D.thenDo move over) (face.lift_left _ _ _)).trans (prior.name point.1).property)⟩
  read arrow := by
    let original : Lifts cover over := ⟨D.thenDo arrow.val face.left, (D.assoc _ _ _).trans arrow.property⟩
    refine ⟨prior.read original, D.thenDo arrow.val face.right, ?_⟩
    have reads := congrArg Subtype.val (prior.name_read original)
    exact (congrArg (fun move => D.thenDo move boundary) reads).trans
      ((D.assoc arrow.val face.left boundary).trans
        ((congrArg (D.thenDo arrow.val) face.square).trans (D.assoc arrow.val face.right ends).symm))
  read_name point := by
    let named := face.lift (prior.name point.1).val point.2.val point.2.property
    have back : prior.read
        ⟨D.thenDo named face.left,
          (D.assoc _ _ _).trans ((D.assoc _ _ _).symm.trans
            ((congrArg (fun move => D.thenDo move over) (face.lift_left _ _ _)).trans (prior.name point.1).property))⟩ = point.1 :=
      (congrArg prior.read (Subtype.ext (face.lift_left _ _ _))).trans (prior.read_name point.1)
    exact payload_ext back (face.lift_right _ _ _)
  name_read arrow := by
    let original : Lifts cover over := ⟨D.thenDo arrow.val face.left, (D.assoc _ _ _).trans arrow.property⟩
    apply Subtype.ext
    apply (face.unique _ _ _ arrow.val ?_ rfl).symm
    exact congrArg Subtype.val (prior.name_read original).symm

end Chart

/-- Read arbitrary finite actual identity-telescope towers. Even for
    a nonidentity marked left leg, every layer sees its whole path
    with the original lower-level boundary fixed. -/
def chart (cover : D.Hom Z X) {n : Nat} {T : D.Obj} {over : D.Hom T X} :
    Tower D X n over → Chart cover over
  | .root => Chart.root cover
  | .add prior face => (chart cover prior).layer face

end Charts

section Restriction

variable {Y Z T : D.Obj} {n : Nat} {over : D.Hom T X}
  {cover : D.Hom Y X} {later : D.Hom Z X} (tower : Tower D X n over)
  (move : D.Hom Y Z) (commutes : D.thenDo move later = cover)

/-- Reindex the entire tuple along an actual refinement of the left leg. -/
def restrict (point : (chart later tower).Payload) : (chart cover tower).Payload :=
  let value := (chart later tower).name point
  (chart cover tower).read ⟨D.thenDo move value.val,
    (D.assoc move value.val over).trans ((congrArg (D.thenDo move) value.property).trans commutes)⟩

theorem restrict_name (point : (chart later tower).Payload) :
    ((chart cover tower).name (restrict tower move commutes point)).val =
      D.thenDo move ((chart later tower).name point).val :=
  congrArg Subtype.val ((chart cover tower).name_read _)

theorem restrict_iff (point : (chart later tower).Payload) (original : (chart cover tower).Payload) :
    restrict tower move commutes point = original ↔
      D.thenDo move ((chart later tower).name point).val = ((chart cover tower).name original).val := by
  constructor
  · intro same
    exact (restrict_name tower move commutes point).symm.trans
      (congrArg (fun p => ((chart cover tower).name p).val) same)
  · intro same
    have named := Subtype.ext ((restrict_name tower move commutes point).trans same)
    exact ((chart cover tower).read_name _).symm.trans
      ((congrArg (chart cover tower).read named).trans ((chart cover tower).read_name _))

theorem restrict_last {K P : D.Obj} {boundary : D.Hom T K} {ends : D.Hom P K}
    (face : Pullback boundary ends) (point : (chart later (.add tower face)).Payload) :
    (restrict (.add tower face) move commutes point).2.val = D.thenDo move point.2.val :=
  (D.assoc _ _ _).trans (congrArg (D.thenDo move) (face.lift_right _ _ _))

end Restriction

section Roofs

variable (marked : ∀ {before after : D.Obj}, D.Hom before after → Prop)
  {n : Nat} {T : D.Obj} {over : D.Hom T X} (tower : Tower D X n over)

/-- These are exactly the fixed-base section roofs. The apex is over
    the base by its original marked left leg. -/
abbrev SectionRoof := {roof : Cocycle marked X T // D.thenDo roof.right over = roof.left}

def sections : SortCategory.{max u v,v} where
  Obj := SectionRoof marked (over := over)
  Hom first next := Cocycle.Refinement marked first.val next.val
  id first := Cocycle.Refinement.identity marked first.val
  thenDo first next := Cocycle.Refinement.compose marked first next
  id_then move := Cocycle.Refinement.ext marked (D.id_then move.value)
  then_id move := Cocycle.Refinement.ext marked (D.then_id move.value)
  assoc first next last := Cocycle.Refinement.ext marked (D.assoc first.value next.value last.value)

structure TupleRoof where
  apex : D.Obj
  left : D.Hom apex X
  cover : marked left
  data : (chart left tower).Payload

def TupleRoof.name (point : TupleRoof marked tower) : SectionRoof marked (over := over) :=
  let named := (chart point.left tower).name point.data
  ⟨⟨point.apex, point.left, named.val, point.cover⟩, named.property⟩

def TupleRoof.read (point : SectionRoof marked (over := over)) : TupleRoof marked tower :=
  ⟨point.val.apex, point.val.left, point.val.cover, (chart point.val.left tower).read ⟨point.val.right, point.property⟩⟩

theorem TupleRoof.name_read (point : SectionRoof marked (over := over)) :
    TupleRoof.name marked tower (TupleRoof.read marked tower point) = point := by
  let reading := chart point.val.left tower
  have same := congrArg Subtype.val (reading.name_read ⟨point.val.right, point.property⟩)
  apply Subtype.ext
  exact congrArg (fun map => Cocycle.mk point.val.apex point.val.left map point.val.cover) same

theorem TupleRoof.read_name (point : TupleRoof marked tower) :
    TupleRoof.read marked tower (TupleRoof.name marked tower point) = point :=
  congrArg (TupleRoof.mk point.apex point.left point.cover) ((chart point.left tower).read_name point.data)

structure Refinement (first next : TupleRoof marked tower) where
  value : D.Hom first.apex next.apex
  left : D.thenDo value next.left = first.left
  coordinates : D.thenDo value (chart next.left tower |>.name next.data).val =
    (chart first.left tower |>.name first.data).val

theorem Refinement.reads {first next : TupleRoof marked tower} (f : Refinement marked tower first next) :
    restrict tower f.value f.left next.data = first.data :=
  (restrict_iff tower f.value f.left next.data first.data).mpr f.coordinates

private theorem Refinement.ext {first next : TupleRoof marked tower}
    {f g : Refinement marked tower first next} (same : f.value = g.value) : f = g := by
  cases f
  cases g
  cases same
  rfl

/-- The full category of path-tuple roofs retains all strict refinements
    between their varying original denominators. -/
def tuples : SortCategory.{max u v,v} where
  Obj := TupleRoof marked tower
  Hom := Refinement marked tower
  id first := ⟨D.id first.apex, D.id_then first.left, D.id_then _⟩
  thenDo {_ _ c} f g := ⟨D.thenDo f.value g.value,
    (D.assoc f.value g.value c.left).trans ((congrArg (D.thenDo f.value) g.left).trans f.left),
    (D.assoc f.value g.value _).trans ((congrArg (D.thenDo f.value) g.coordinates).trans f.coordinates)⟩
  id_then move := Refinement.ext marked tower (D.id_then move.value)
  then_id move := Refinement.ext marked tower (D.then_id move.value)
  assoc first next last := Refinement.ext marked tower (D.assoc first.value next.value last.value)

def name : Functor (tuples marked tower) (sections marked (over := over)) where
  obj := TupleRoof.name marked tower
  map move := ⟨move.value, move.left, move.coordinates⟩
  map_id _ := rfl
  map_comp _ _ := rfl

def read : Functor (sections marked (over := over)) (tuples marked tower) where
  obj := TupleRoof.read marked tower
  map {a b} move := ⟨move.value, move.left, by
    have first := congrArg Subtype.val
      ((chart a.val.left tower).name_read ⟨a.val.right, a.property⟩)
    have next := congrArg Subtype.val
      ((chart b.val.left tower).name_read ⟨b.val.right, b.property⟩)
    exact (congrArg (D.thenDo move.value) next).trans (move.right.trans first.symm)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

private theorem sectionRef_heq {a b a' b' : SectionRoof marked (over := over)}
    (first : a = a') (next : b = b')
    {f : Cocycle.Refinement marked a.val b.val} {g : Cocycle.Refinement marked a'.val b'.val}
    (same : HEq f.value g.value) : HEq f g := by
  cases first
  cases next
  exact heq_of_eq (Cocycle.Refinement.ext marked (eq_of_heq same))

private theorem tupleRef_heq {a b a' b' : TupleRoof marked tower}
    (first : a = a') (next : b = b')
    {f : Refinement marked tower a b} {g : Refinement marked tower a' b'}
    (same : HEq f.value g.value) : HEq f g := by
  cases first
  cases next
  exact heq_of_eq (Refinement.ext marked tower (eq_of_heq same))

theorem read_name :
    (name marked tower).comp (read marked tower) = Nerve.identity (tuples marked tower) := by
  apply Functor.ext_pointwise (TupleRoof.read_name marked tower)
  intro a b move
  exact tupleRef_heq marked tower (TupleRoof.read_name marked tower a) (TupleRoof.read_name marked tower b) HEq.rfl

theorem name_read :
    (read marked tower).comp (name marked tower) = Nerve.identity (sections marked (over := over)) := by
  apply Functor.ext_pointwise (TupleRoof.name_read marked tower)
  intro a b move
  exact sectionRef_heq marked (TupleRoof.name_read marked tower a) (TupleRoof.name_read marked tower b) HEq.rfl

/-- All dimensions of the actual cocycle nerve read back exactly, and
    each reading keeps the same strict refinement arrow. -/
theorem read_name_simplex {d : Nat} (simplex : Nerve.Simplex (tuples marked tower) d) :
    Nerve.map (read marked tower) (Nerve.map (name marked tower) simplex) = simplex :=
  congrArg (Nerve.map · simplex) (read_name marked tower)

theorem name_read_simplex {d : Nat} (simplex : Nerve.Simplex (sections marked (over := over)) d) :
    Nerve.map (name marked tower) (Nerve.map (read marked tower) simplex) = simplex :=
  congrArg (Nerve.map · simplex) (name_read marked tower)

def graph (idMarked : marked (D.id X)) (point : Lifts (D.id X) over) : SectionRoof marked (over := over) :=
  ⟨⟨X, D.id X, point.val, idMarked⟩, point.property⟩

theorem graph_reads (idMarked : marked (D.id X)) (point : Lifts (D.id X) over) :
    ((read marked tower).obj (graph marked idMarked point)).data = (chart (D.id X) tower).read point := rfl

end Roofs

end NatCubical.Glue.Sections.SignatureIdentityTelescopeSectionRoofs
