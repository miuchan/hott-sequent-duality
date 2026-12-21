import SyntacticCwFHammockMappingSpaces

namespace SyntacticCwF.Hammock

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Functor Inverse)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves
open NatCubical.Glue.Sections.SignatureSimplicialRealization (Simplicial)

universe u

variable {C D E : SortCategory.{u,u}} {M : Marking C} (N : Marking D) (F : Functor C D)
  (keeps : ∀ {X Y} (arrow : C.Hom X Y), M.weak arrow → N.weak (F.map arrow))

namespace Column

variable {n : Nat}

/-- Apply a marked functor to every row and vertical arrow of a column. -/
def mapColumn (column : Column M n) : Column N n :=
  ⟨column.diagram.comp F, fun step => keeps (column.diagram.map step) (column.marked step)⟩

/-- The horizontal comparison is the mapped natural transformation. -/
def mapHom {first next : Column M n} (arrow : Hom first next) :
    Hom (mapColumn N F keeps first) (mapColumn N F keeps next) where
  component i := F.map (arrow.component i)
  natural {a b} step :=
    (F.map_comp (first.diagram.map step) (arrow.component b)).symm.trans
      ((congrArg F.map (arrow.natural step)).trans (F.map_comp (arrow.component a) (next.diagram.map step)))

/-- The actual functor on marked columns in a fixed ordinal degree. -/
def mapFunctor (n : Nat) : Functor (category M n) (category N n) where
  obj := mapColumn N F keeps
  map := mapHom N F keeps
  map_id X := hom_ext fun i => F.map_id (X.diagram.obj i)
  map_comp first next := hom_ext fun i => F.map_comp (first.component i) (next.component i)

theorem map_marked {first next : Column M n} {arrow : Hom first next} (weak : (marking M n).weak arrow) :
    (marking N n).weak ((mapFunctor N F keeps n).map arrow) :=
  fun i => keeps (arrow.component i) (weak i)

theorem map_constant (n : Nat) (X : C.Obj) :
    (mapFunctor N F keeps n).obj (constant M n X) = constant N n (F.obj X) := by
  apply ext
  refine Functor.ext_pointwise (fun _ => rfl) ?_
  intro _ _ _
  exact heq_of_eq (F.map_id X)

theorem map_restrict {m n : Nat} (shape : Nerve.OrdinalMap m n) :
    (mapFunctor N F keeps n).comp (restrictFunctor N shape) =
      (restrictFunctor M shape).comp (mapFunctor N F keeps m) := rfl

theorem mapFunctor_id (M : Marking C) (n : Nat) :
    mapFunctor M (Nerve.identity C) (fun _ weak => weak) n = Nerve.identity (category M n) := rfl

theorem mapFunctor_comp (P : Marking E) (G : Functor D E)
    (later : ∀ {X Y} (arrow : D.Hom X Y), N.weak arrow → P.weak (G.map arrow)) (n : Nat) :
    (mapFunctor N F keeps n).comp (mapFunctor P G later n) =
      mapFunctor P (F.comp G) (fun arrow weak => later (F.map arrow) (keeps arrow weak)) n := rfl

end Column

private theorem map_heq {A B : SortCategory.{u,u}} (F : Functor A B)
    {X Y X' Y' : A.Obj} (source : X = X') (target : Y = Y')
    {f : A.Hom X Y} {g : A.Hom X' Y'} (same : HEq f g) : HEq (F.map f) (F.map g) := by
  cases source
  cases target
  exact heq_of_eq (congrArg F.map (eq_of_heq same))

private theorem functor_map_heq {A B : SortCategory.{u,u}} {F G : Functor A B} (same : F = G)
    {X Y : A.Obj} (arrow : A.Hom X Y) : HEq (F.map arrow) (G.map arrow) := by
  cases same
  rfl

private theorem id_heq {A : SortCategory.{u,u}} {X Y : A.Obj} (same : X = Y) : HEq (A.id X) (A.id Y) := by
  cases same
  rfl

private theorem thenDo_heq {A : SortCategory.{u,u}} {X Y Z X' Y' Z' : A.Obj}
    (source : X = X') (middle : Y = Y') (target : Z = Z')
    {f : A.Hom X Y} {g : A.Hom Y Z} {f' : A.Hom X' Y'} {g' : A.Hom Y' Z'}
    (first : HEq f f') (next : HEq g g') : HEq (A.thenDo f g) (A.thenDo f' g') := by
  cases source
  cases middle
  cases target
  cases eq_of_heq first
  cases eq_of_heq next
  rfl

private noncomputable def mappedColumns (n : Nat) :
    Functor (Word.reducedCategory (Column.marking M n)) (Word.reducedCategory (Column.marking N n)) :=
  Word.mapReduced (Column.marking N n) (Column.mapFunctor N F keeps n)
    (fun _ weak => Column.map_marked N F keeps weak)

private noncomputable def restrictedColumns (M : Marking C) {m n : Nat} (shape : Nerve.OrdinalMap m n) :
    Functor (Word.reducedCategory (Column.marking M n)) (Word.reducedCategory (Column.marking M m)) :=
  Word.mapReduced (Column.marking M m) (Column.restrictFunctor M shape)
    (fun _ weak => Column.restrict_marked shape weak)

private def changeEnds {A : SortCategory.{u,u}} {X Y X' Y' : A.Obj}
    (source : X = X') (target : Y = Y') (arrow : A.Hom X Y) : A.Hom X' Y' := by
  cases source
  cases target
  exact arrow

private theorem changeEnds_heq {A : SortCategory.{u,u}} {X Y X' Y' : A.Obj}
    (source : X = X') (target : Y = Y') (arrow : A.Hom X Y) :
    HEq (changeEnds source target arrow) arrow := by
  cases source
  cases target
  rfl

private noncomputable def mapGrade {n : Nat} {X Y : C.Obj} (word : Grade M n X Y) :
    Grade N n (F.obj X) (F.obj Y) :=
  changeEnds (A := Word.reducedCategory (Column.marking N n)) (Column.map_constant N F keeps n X) (Column.map_constant N F keeps n Y)
    ((mappedColumns N F keeps n).map word)

private theorem mapGrade_heq {n : Nat} {X Y : C.Obj} (word : Grade M n X Y) :
    HEq (mapGrade N F keeps word) ((mappedColumns N F keeps n).map word) :=
  changeEnds_heq (A := Word.reducedCategory (Column.marking N n)) (Column.map_constant N F keeps n X) (Column.map_constant N F keeps n Y)
    ((mappedColumns N F keeps n).map word)

private theorem endpointLength {n : Nat} {A B A' B' : (Column.category N n).Obj}
    (left : A = A') (right : B = B') (word : Word.Reduced (M := Column.marking N n) A B) :
    (changeEnds (A := Word.reducedCategory (Column.marking N n)) left right word).val.length = word.val.length := by
  cases left
  cases right
  rfl

/-- Mapping a reduced word, reducing it and restoring its two constant
    ends gives a functor on every hammock degree. -/
noncomputable def mapDegree (n : Nat) : Functor (degree M n) (degree N n) where
  obj := F.obj
  map word := mapGrade N F keeps word
  map_id X := eq_of_heq <|
    (mapGrade_heq N F keeps ((degree M n).id X)).trans <|
      (heq_of_eq ((mappedColumns N F keeps n).map_id (Column.constant M n X))).trans <|
        id_heq (A := Word.reducedCategory (Column.marking N n)) (Column.map_constant N F keeps n X)
  map_comp {X Y Z} first next := eq_of_heq <|
    (mapGrade_heq N F keeps ((degree M n).thenDo first next)).trans <|
      (heq_of_eq ((mappedColumns N F keeps n).map_comp first next)).trans <|
        thenDo_heq (A := Word.reducedCategory (Column.marking N n)) (Column.map_constant N F keeps n X) (Column.map_constant N F keeps n Y) (Column.map_constant N F keeps n Z)
          (mapGrade_heq N F keeps first).symm (mapGrade_heq N F keeps next).symm

private theorem mappedColumns_restrict {m n : Nat} (shape : Nerve.OrdinalMap m n) :
    (mappedColumns N F keeps n).comp (restrictedColumns N shape) =
      (restrictedColumns M shape).comp (mappedColumns N F keeps m) :=
  (Word.mapReduced_comp (Column.marking N n) (Column.marking N m) (Column.mapFunctor N F keeps n)
    (Column.restrictFunctor N shape) (fun _ good => Column.map_marked N F keeps good)
    (fun _ good => Column.restrict_marked shape good)).trans
      (Word.mapReduced_comp (Column.marking M m) (Column.marking N m) (Column.restrictFunctor M shape)
        (Column.mapFunctor N F keeps m) (fun _ good => Column.restrict_marked shape good)
        (fun _ good => Column.map_marked N F keeps good)).symm

/-- The actual simplicial map on Dwyer–Kan reduced hammock mapping
    spaces induced by a marked functor. -/
noncomputable def mapMappingSpace (X Y : C.Obj) :
    Simplicial.Map (mappingSpace M X Y) (mappingSpace N (F.obj X) (F.obj Y)) where
  apply {n} word := (mapDegree N F keeps n).map word
  natural {m n} shape word := by
    apply eq_of_heq
    have restricted := map_heq (restrictedColumns N shape)
      (Column.map_constant N F keeps n X).symm (Column.map_constant N F keeps n Y).symm
      (mapGrade_heq N F keeps word)
    exact (mapGrade_heq N F keeps ((restriction M shape).map word)).trans
      ((functor_map_heq (mappedColumns_restrict N F keeps shape) word).symm.trans restricted.symm)

/-- The marked functor cannot create a new column after normalization. -/
theorem mapMappingSpace_length_le {n : Nat} {X Y : C.Obj} (word : Grade M n X Y) :
    ((mapMappingSpace N F keeps X Y).apply word).val.length ≤ word.val.length := by
  have reads := endpointLength N (Column.map_constant N F keeps n X) (Column.map_constant N F keeps n Y)
    ((mappedColumns N F keeps n).map word)
  apply Nat.le_trans (Nat.le_of_eq reads)
  change (Word.reduce (word.val.map (Column.marking N n) (Column.mapFunctor N F keeps n) _)).val.length ≤ word.val.length
  exact Nat.le_trans (Word.length_reduce_le _) (Nat.le_of_eq (Word.length_map _ _ _ _))

section FunctorLaws

variable (P : Marking E) (G : Functor D E)
  (later : ∀ {X Y} (arrow : D.Hom X Y), N.weak arrow → P.weak (G.map arrow))

theorem mapMappingSpace_identity (M : Marking C) (X Y : C.Obj) :
    mapMappingSpace M (Nerve.identity C) (fun _ good => good) X Y =
      Simplicial.Map.identity (mappingSpace M X Y) := by
  apply Simplicial.Map.ext
  intro n word
  apply eq_of_heq
  have unchanged :
      mappedColumns M (Nerve.identity C) (fun _ good => good) n =
        Nerve.identity (Word.reducedCategory (Column.marking M n)) :=
    Word.mapReduced_identity
  exact (mapGrade_heq M (Nerve.identity C) (fun _ good => good) word).trans
    (functor_map_heq unchanged word)

theorem mapMappingSpace_comp (X Y : C.Obj) :
    (mapMappingSpace N F keeps X Y).thenMap (mapMappingSpace P G later (F.obj X) (F.obj Y)) =
      mapMappingSpace P (F.comp G) (fun arrow good => later (F.map arrow) (keeps arrow good)) X Y := by
  apply Simplicial.Map.ext
  intro n word
  apply eq_of_heq
  have middle := map_heq (mappedColumns P G later n)
    (Column.map_constant N F keeps n X).symm (Column.map_constant N F keeps n Y).symm (mapGrade_heq N F keeps word)
  have joined :
      (mappedColumns N F keeps n).comp (mappedColumns P G later n) =
        mappedColumns P (F.comp G) (fun arrow good => later (F.map arrow) (keeps arrow good)) n :=
    Word.mapReduced_comp (Column.marking N n) (Column.marking P n)
      (Column.mapFunctor N F keeps n) (Column.mapFunctor P G later n)
      (fun _ good => Column.map_marked N F keeps good) (fun _ good => Column.map_marked P G later good)
  exact (mapGrade_heq P G later (mapGrade N F keeps word)).trans (middle.trans
    ((functor_map_heq joined word).trans
      (mapGrade_heq P (F.comp G) (fun arrow good => later (F.map arrow) (keeps arrow good)) word).symm))

theorem mapMappingSpace_unit (X : C.Obj) :
    (unit M X).thenMap (mapMappingSpace N F keeps X X) = unit N (F.obj X) := by
  apply Simplicial.Map.ext
  intro n _
  exact (mapDegree N F keeps n).map_id X

theorem mapMappingSpace_composition {n : Nat} {X Y Z : C.Obj} (first : Grade M n X Y) (next : Grade M n Y Z) :
    (mapMappingSpace N F keeps X Z).apply ((composition M X Y Z).apply (first, next)) =
      (composition N (F.obj X) (F.obj Y) (F.obj Z)).apply
        ((mapMappingSpace N F keeps X Y).apply first, (mapMappingSpace N F keeps Y Z).apply next) :=
  (mapDegree N F keeps n).map_comp first next

end FunctorLaws

private theorem mapMappingSpace_functor_heq {G : Functor C D}
    (same : F = G) (marks : ∀ {X Y} (arrow : C.Hom X Y), M.weak arrow → N.weak (G.map arrow))
    (X Y : C.Obj) :
    HEq (mapMappingSpace N F keeps X Y) (mapMappingSpace N G marks X Y) := by
  cases same
  rfl

private theorem mapMappingSpace_ends_heq {X Y X' Y' : C.Obj} (left : X = X') (right : Y = Y') :
    HEq (mapMappingSpace N F keeps X Y) (mapMappingSpace N F keeps X' Y') := by
  cases left
  cases right
  rfl

private theorem mappingSpace_ends (M : Marking C) {X Y X' Y' : C.Obj} (left : X = X') (right : Y = Y') :
    mappingSpace M X Y = mappingSpace M X' Y' := by
  cases left
  cases right
  rfl

private theorem cast_heq {A B : Type u} (same : A = B) (value : A) : HEq (cast same value) value := by
  cases same
  rfl

private theorem thenMap_heq {A B C A' B' C' : Simplicial.{u}} (source : A = A') (middle : B = B') (target : C = C')
    {f : Simplicial.Map A B} {g : Simplicial.Map B C} {f' : Simplicial.Map A' B'} {g' : Simplicial.Map B' C'}
    (first : HEq f f') (next : HEq g g') : HEq (f.thenMap g) (f'.thenMap g') := by
  cases source
  cases middle
  cases target
  cases eq_of_heq first
  cases eq_of_heq next
  rfl

/-- A strict relative inverse induces an inverse of actual reduced
    hammock mapping simplicial sets. The reverse uses only the endpoint
    equalities of the strict inverse functor equations. -/
noncomputable def inverseMappingSpace (G : Functor D C)
    (later : ∀ {X Y} (arrow : D.Hom X Y), N.weak arrow → M.weak (G.map arrow))
    (left : F.comp G = Nerve.identity C) (right : G.comp F = Nerve.identity D) (X Y : C.Obj) :
    Inverse (E := Simplicial.category) (mapMappingSpace N F keeps X Y) := by
  let forward := mapMappingSpace N F keeps X Y
  let originalReverse := mapMappingSpace M G later (F.obj X) (F.obj Y)
  let leftX : G.obj (F.obj X) = X := congrArg (fun functor : Functor C C => functor.obj X) left
  let leftY : G.obj (F.obj Y) = Y := congrArg (fun functor : Functor C C => functor.obj Y) left
  let endpoints := mappingSpace_ends M leftX leftY
  let inverse := cast (congrArg (Simplicial.Map (mappingSpace N (F.obj X) (F.obj Y))) endpoints) originalReverse
  have inverseRead : HEq inverse originalReverse := cast_heq _ _
  refine ⟨inverse, ?_, ?_⟩
  · apply eq_of_heq
    have joined := mapMappingSpace_comp N F keeps M G later X Y
    have identity := mapMappingSpace_functor_heq M (F.comp G) (fun arrow good => later (F.map arrow) (keeps arrow good))
      left (fun _ good => good) X Y
    exact (thenMap_heq rfl rfl endpoints.symm (HEq.rfl : HEq forward forward) inverseRead).trans
      ((heq_of_eq joined).trans (identity.trans (heq_of_eq (mapMappingSpace_identity M X Y))))
  · apply eq_of_heq
    have outerEnds := mappingSpace_ends N (congrArg F.obj leftX).symm (congrArg F.obj leftY).symm
    have secondRead := mapMappingSpace_ends_heq N F keeps leftX.symm leftY.symm
    have joined := mapMappingSpace_comp M G later N F keeps (F.obj X) (F.obj Y)
    have identity := mapMappingSpace_functor_heq N (G.comp F) (fun arrow good => keeps (G.map arrow) (later arrow good))
      right (fun _ good => good) (F.obj X) (F.obj Y)
    exact (thenMap_heq rfl endpoints.symm outerEnds inverseRead secondRead).trans
      ((heq_of_eq joined).trans (identity.trans (heq_of_eq (mapMappingSpace_identity N (F.obj X) (F.obj Y)))))

/-- Pull a marking back along a functor. -/
def Marking.pullback (N : Marking D) (F : Functor C D) : Marking C where
  weak arrow := N.weak (F.map arrow)
  identity X := (F.map_id X).symm ▸ N.identity (F.obj X)
  compose {_ _ _} {f g} low high := (F.map_comp f g).symm ▸ N.compose low high

end SyntacticCwF.Hammock
