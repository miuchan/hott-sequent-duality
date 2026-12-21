import SyntacticCwFHammockFunctoriality

namespace SyntacticCwF.Hammock.AdjoinTerminal

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization
  (Functor Transformation Inverse)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves
open NatCubical.Glue.Sections.SignatureSimplicialRealization (Simplicial)

universe u

variable (C : SortCategory.{u,u})

/-- A new terminal object has one incoming map from every old object and
    only its identity as an outgoing map. -/
def Hom : Option C.Obj → Option C.Obj → Type u
  | _, none => PUnit
  | some a, some b => C.Hom a b
  | none, some _ => PEmpty

private def id : (a : Option C.Obj) → Hom C a a
  | some a => C.id a
  | none => PUnit.unit

private def thenDo : {a b c : Option C.Obj} → Hom C a b → Hom C b c → Hom C a c
  | some _, some _, some _, f, g => C.thenDo f g
  | _, _, none, _, _ => PUnit.unit
  | none, some _, some _, f, _ => PEmpty.elim f
  | _, none, some _, _, g => PEmpty.elim g

def category : SortCategory.{u,u} where
  Obj := Option C.Obj
  Hom := Hom C
  id := id C
  thenDo := thenDo C
  id_then {a b} f := by
    cases a <;> cases b
    · cases f; rfl
    · exact f.elim
    · cases f; rfl
    · exact C.id_then f
  then_id {a b} f := by
    cases a <;> cases b
    · cases f; rfl
    · exact f.elim
    · cases f; rfl
    · exact C.then_id f
  assoc {a b c d} f g h := by
    cases d
    · exact Subsingleton.elim (α := PUnit) _ _
    · cases c
      · exact h.elim
      · cases b
        · exact g.elim
        · cases a
          · exact f.elim
          · exact C.assoc f g h

/-- Include the unchanged original category. -/
def includeOld : Functor C (category C) where
  obj := some
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

def terminal : (category C).Obj := none

def toTerminal (a : (category C).Obj) : (category C).Hom a (terminal C) :=
  PUnit.unit

theorem terminal_unique {a : (category C).Obj} (f g : (category C).Hom a (terminal C)) : f = g :=
  Subsingleton.elim (α := PUnit) f g

variable {C} (M : Marking C)

private def weak : {a b : Option C.Obj} → Hom C a b → Prop
  | some _, some _, f => M.weak f
  | none, none, _ => True
  | _, _, _ => False

/-- The new terminal arrows from old objects are not marked. -/
def marking : Marking (category C) where
  weak := weak M
  identity a := by
    cases a
    · trivial
    · apply M.identity
  compose {a b c} {f g} first next := by
    cases a <;> cases b <;> cases c
    all_goals first | exact M.compose first next | contradiction | trivial

theorem includesMarked {a b : C.Obj} (f : C.Hom a b) (marked : M.weak f) :
    (marking M).weak ((includeOld C).map f) := marked

noncomputable abbrev compare (X Y : C.Obj) :=
  mapMappingSpace (marking M) (includeOld C) (includesMarked M) X Y

private theorem marked_same_kind {a b : (category C).Obj} (f : (category C).Hom a b) (good : (marking M).weak f) :
    a.isSome = b.isSome := by
  cases a <;> cases b <;> first | rfl | contradiction

private theorem fromTerminal {a b : (category C).Obj} (f : (category C).Hom a b) (isNew : a = none) :
    b = none := by
  cases isNew
  cases b
  · rfl
  · exact f.elim

private abbrev columns (n : Nat) := Column.category (marking M) n
private abbrev oldColumns (n : Nat) := Column.category M n
private abbrev columnInclude (n : Nat) := Column.mapFunctor (marking M) (includeOld C) (includesMarked M) n

private def NewColumn {n : Nat} (c : (columns M n).Obj) := c.diagram.obj 0 = none

private theorem backward_new {n : Nat} {a b : (columns M n).Obj}
    (f : Edge (Column.marking (marking M) n) .backward a b) (isNew : NewColumn M a) : NewColumn M b := by
  have same := (marked_same_kind M (f.val.component 0) (f.property 0)).trans (congrArg Option.isSome isNew)
  change b.diagram.obj 0 = none
  generalize b.diagram.obj 0 = obj at same ⊢
  cases obj <;> first | rfl | contradiction

private theorem forward_new {n : Nat} {a b : (columns M n).Obj}
    (f : Edge (Column.marking (marking M) n) .forward a b) (isNew : NewColumn M a) : NewColumn M b :=
  fromTerminal (f.component 0) isNew

private theorem word_new {n : Nat} {a b : (columns M n).Obj}
    (word : Word (Column.marking (marking M) n) a b) (isNew : NewColumn M a) : NewColumn M b := by
  induction word with
  | nil => exact isNew
  | cons direction arrow tail ih =>
    cases direction
    · exact ih (forward_new M arrow isNew)
    · exact ih (backward_new M arrow isNew)

private theorem oldRow {n : Nat} (column : (columns M n).Obj) (old : ¬ NewColumn M column) (i : Fin (n+1)) :
    ∃ a, some a = column.diagram.obj i := by
  have occupied : (column.diagram.obj 0).isSome = true := by
    unfold NewColumn at old
    generalize column.diagram.obj 0 = obj at old ⊢
    cases obj
    · exact False.elim (old rfl)
    · rfl
  let step : (Nerve.ordinal n).Hom 0 i := ⟨Nat.zero_le _⟩
  have there := (marked_same_kind M (column.diagram.map step) (column.marked step)).symm.trans occupied
  generalize column.diagram.obj i = obj at there ⊢
  cases obj with
  | none => contradiction
  | some vertex => exact ⟨vertex, rfl⟩

private def readHom {x y : (category C).Obj} {a b : C.Obj}
    (left : some a = x) (right : some b = y) (f : (category C).Hom x y) : C.Hom a b := by
  cases left
  cases right
  exact f

private theorem readHom_names {x y : (category C).Obj} {a b : C.Obj}
    (left : some a = x) (right : some b = y) (f : (category C).Hom x y) :
    HEq ((includeOld C).map (readHom left right f)) f := by
  cases left
  cases right
  rfl

private theorem readHom_id {x : (category C).Obj} {a : C.Obj} (reads : some a = x) :
    readHom reads reads ((category C).id x) = C.id a := by
  cases reads
  rfl

private theorem readHom_then {x y z : (category C).Obj} {a b c : C.Obj}
    (left : some a = x) (middle : some b = y) (right : some c = z)
    (f : (category C).Hom x y) (g : (category C).Hom y z) :
    readHom left right ((category C).thenDo f g) = C.thenDo (readHom left middle f) (readHom middle right g) := by
  cases left
  cases middle
  cases right
  rfl

private theorem readHom_marked {x y : (category C).Obj} {a b : C.Obj}
    (left : some a = x) (right : some b = y) (f : (category C).Hom x y) (good : (marking M).weak f) :
    M.weak (readHom left right f) := by
  cases left
  cases right
  exact good

section ReadColumn

variable {n : Nat} (column : (columns M n).Obj) (old : ¬ NewColumn M column)

private noncomputable abbrev readObject (i : Fin (n+1)) : C.Obj := Classical.choose (oldRow M column old i)
private theorem readObject_names (i : Fin (n+1)) : some (readObject M column old i) = column.diagram.obj i :=
  Classical.choose_spec (oldRow M column old i)

private noncomputable def readColumn : (oldColumns M n).Obj where
  diagram := {
    obj := readObject M column old
    map {a b} step := readHom (readObject_names M column old a) (readObject_names M column old b) (column.diagram.map step)
    map_id i := (congrArg (readHom (readObject_names M column old i) (readObject_names M column old i))
      (column.diagram.map_id i)).trans (readHom_id (readObject_names M column old i))
    map_comp {a b c} f g := (congrArg (readHom (readObject_names M column old a) (readObject_names M column old c))
      (column.diagram.map_comp f g)).trans (readHom_then (readObject_names M column old a)
        (readObject_names M column old b) (readObject_names M column old c) _ _) }
  marked {a b} step := readHom_marked M (readObject_names M column old a) (readObject_names M column old b)
    (column.diagram.map step) (column.marked step)

private theorem readColumn_names : (columnInclude M n).obj (readColumn M column old) = column := by
  apply Column.ext
  exact Functor.ext_pointwise (readObject_names M column old) (fun {_ _} _ => readHom_names _ _ _)

end ReadColumn

private theorem columnArrow_heq {n : Nat} {first next : (columns M n).Obj} (same : first = next)
    {a b : Fin (n+1)} (step : (Nerve.ordinal n).Hom a b) :
    HEq (first.diagram.map step) (next.diagram.map step) := by
  cases same
  rfl

private theorem oldHom_heq {a b a' b' : C.Obj} (first : a = a') (next : b = b')
    {f : C.Hom a b} {g : C.Hom a' b'} (same : HEq ((includeOld C).map f) ((includeOld C).map g)) : HEq f g := by
  cases first
  cases next
  exact same

private theorem columnInjective (n : Nat) : Function.Injective (columnInclude M n).obj := by
  intro first next equal
  have objects (i : Fin (n+1)) : first.diagram.obj i = next.diagram.obj i :=
    Option.some.inj (congrArg (fun (d : (columns M n).Obj) => d.diagram.obj i) equal)
  apply Column.ext
  refine Functor.ext_pointwise objects ?_
  intro a b step
  exact oldHom_heq (objects a) (objects b) (columnArrow_heq M equal step)

private abbrev keepColumn {n : Nat} {a b : (oldColumns M n).Obj}
    (move : (oldColumns M n).Hom a b) (marked : (Column.marking M n).weak move) :=
  Column.map_marked (marking M) (includeOld C) (includesMarked M) (arrow := move) marked

private noncomputable def readEdge {n : Nat} {a b : (columns M n).Obj} {a' b' : (oldColumns M n).Obj}
    (left : (columnInclude M n).obj a' = a) (right : (columnInclude M n).obj b' = b)
    {d : Direction} (arrow : Edge (Column.marking (marking M) n) d a b) : Edge (Column.marking M n) d a' b' := by
  cases left
  cases right
  cases d with
  | forward => exact ⟨arrow.component, arrow.natural⟩
  | backward => exact ⟨⟨arrow.val.component, arrow.val.natural⟩, arrow.property⟩

private theorem readEdge_names {n : Nat} {a b : (columns M n).Obj} {a' b' : (oldColumns M n).Obj}
    (left : (columnInclude M n).obj a' = a) (right : (columnInclude M n).obj b' = b)
    {d : Direction} (arrow : Edge (Column.marking (marking M) n) d a b) :
    HEq (Edge.map (Column.marking M n) (Column.marking (marking M) n) (columnInclude M n) (keepColumn M)
      (readEdge M left right arrow)) arrow := by
  cases left
  cases right
  cases d
  · apply heq_of_eq
    exact Column.hom_ext (fun _ => rfl)
  · apply heq_of_eq
    exact Subtype.ext (Column.hom_ext (fun _ => rfl))

private theorem consHEq {n : Nat} {a b c a' b' c' : (columns M n).Obj} {d : Direction}
    (left : a = a') (middle : b = b') (right : c = c')
    {f : Edge (Column.marking (marking M) n) d a b} {g : Edge (Column.marking (marking M) n) d a' b'}
    {w : Word (Column.marking (marking M) n) b c} {w' : Word (Column.marking (marking M) n) b' c'}
    (edge : HEq f g) (tail : HEq w w') : HEq (Word.cons d f w) (Word.cons d g w') := by
  cases left
  cases middle
  cases right
  cases eq_of_heq edge
  cases eq_of_heq tail
  rfl

private theorem include_not_new {n : Nat} (a : (oldColumns M n).Obj) : ¬ NewColumn M ((columnInclude M n).obj a) := by
  intro bad
  change some (a.diagram.obj 0) = none at bad
  cases bad

private theorem raw_surj {n : Nat} {a b : (columns M n).Obj}
    (word : Word (Column.marking (marking M) n) a b)
    {first last : (oldColumns M n).Obj} (left : (columnInclude M n).obj first = a) (right : (columnInclude M n).obj last = b) :
    ∃ w : Word (Column.marking M n) first last,
      HEq (w.map (Column.marking (marking M) n) (columnInclude M n) (keepColumn M)) word := by
  induction word generalizing first last with
  | nil vertex =>
    have old := columnInjective M n (left.trans right.symm)
    cases old
    cases left
    exact ⟨.nil first, HEq.rfl⟩
  | @cons vertex middle tip d arrow tail ih =>
    have oldMiddle : ¬ NewColumn M middle := fun appears =>
      include_not_new M last (right.symm ▸ word_new M tail appears)
    let recovered := readColumn M middle oldMiddle
    have middleRead : (columnInclude M n).obj recovered = middle := readColumn_names M middle oldMiddle
    obtain ⟨body, bodyReads⟩ := ih middleRead right
    let head := readEdge M left middleRead arrow
    exact ⟨.cons d head body, consHEq M left middleRead right (readEdge_names M left middleRead arrow) bodyReads⟩

private theorem edge_inj {n : Nat} {a b : (oldColumns M n).Obj} {d : Direction} :
    Function.Injective (Edge.map (Column.marking M n) (Column.marking (marking M) n) (columnInclude M n) (keepColumn M)
      (X := a) (Y := b) (direction := d)) := by
  intro first next same
  cases d with
  | forward => exact Column.hom_ext (fun i => congrArg (fun m => m.component i) same)
  | backward => exact Subtype.ext (Column.hom_ext (fun i => congrArg (fun m => m.val.component i) same))

private theorem cons_data {n : Nat} {a b b' c : (columns M n).Obj} {d e : Direction}
    {f : Edge (Column.marking (marking M) n) d a b} {g : Edge (Column.marking (marking M) n) e a b'}
    {w : Word (Column.marking (marking M) n) b c} {w' : Word (Column.marking (marking M) n) b' c}
    (same : Word.cons d f w = Word.cons e g w') : b = b' ∧ d = e ∧ HEq f g ∧ HEq w w' := by
  cases same
  exact ⟨rfl, rfl, HEq.rfl, HEq.rfl⟩

private theorem raw_inj {n : Nat} {a b : (oldColumns M n).Obj} :
    Function.Injective (fun word : Word (Column.marking M n) a b =>
      word.map (Column.marking (marking M) n) (columnInclude M n) (keepColumn M)) := by
  intro first
  induction first with
  | nil _ =>
    intro next same
    cases next
    · rfl
    · cases same
  | cons d head body ih =>
    intro next same
    cases next with
    | nil => cases same
    | cons e head' body' =>
      obtain ⟨middle, signs, heads, tails⟩ := cons_data M same
      have atMiddle := columnInjective M n middle
      cases atMiddle
      cases signs
      cases edge_inj M (eq_of_heq heads)
      cases ih (eq_of_heq tails)
      rfl

private theorem reflectsUnit {n : Nat} {a b : (oldColumns M n).Obj} {d : Direction}
    (edge : Edge (Column.marking M n) d a b)
    (unit : (Edge.map (Column.marking M n) (Column.marking (marking M) n) (columnInclude M n) (keepColumn M) edge).IsUnit) :
    edge.IsUnit := by
  obtain ⟨same, reads⟩ := unit
  have old := columnInjective M n same
  cases old
  refine ⟨rfl, heq_of_eq (edge_inj M ?_)⟩
  exact (eq_of_heq reads).trans (Edge.map_identity _ _ _ _ _ _).symm

private theorem preservesReduced {n : Nat} {a b : (oldColumns M n).Obj}
    (word : Word (Column.marking M n) a b) (reduced : word.IsReduced) :
    (word.map (Column.marking (marking M) n) (columnInclude M n) (keepColumn M)).IsReduced := by
  induction word with
  | nil vertex => exact Word.nil_reduced _
  | cons direction head tail ih =>
    obtain ⟨nonunit, alternates, tailProtected⟩ := (Word.cons_reduced head tail).mp reduced
    apply (Word.cons_reduced _ _).mpr
    refine ⟨fun unit => nonunit (reflectsUnit M head unit), ?_, ih tailProtected⟩
    cases tail <;> exact alternates

private theorem reflectsReduced {n : Nat} {a b : (oldColumns M n).Obj}
    (word : Word (Column.marking M n) a b)
    (reduced : (word.map (Column.marking (marking M) n) (columnInclude M n) (keepColumn M)).IsReduced) : word.IsReduced :=
  fun _ step => reduced _ (step.map (Column.marking (marking M) n) (columnInclude M n) (keepColumn M))

/-- The actual comparison copies the raw word in every degree. No column is lost in reduction. -/
theorem compare_words {X Y : C.Obj} {n : Nat} (word : Grade M n X Y) :
    ((compare M X Y).apply word).val =
      word.val.map (Column.marking (marking M) n) (columnInclude M n) (keepColumn M) :=
  congrArg Subtype.val (Word.reduce_reduced ⟨_, preservesReduced M word.val word.property⟩)

private theorem compare_inj (X Y : C.Obj) (n : Nat) : Function.Injective ((compare M X Y).apply (n := n)) := by
  intro a b same
  apply Subtype.ext
  exact raw_inj M ((compare_words M a).symm.trans ((congrArg Subtype.val same).trans (compare_words M b)))

private theorem compare_surj (X Y : C.Obj) (n : Nat) : Function.Surjective ((compare M X Y).apply (n := n)) := by
  intro word
  have names X : (columnInclude M n).obj (Column.constant M n X) = Column.constant (marking M) n (some X) := rfl
  obtain ⟨raw, mapped⟩ := raw_surj M word.val (names X) (names Y)
  have reads := eq_of_heq mapped
  let old : Grade M n X Y := ⟨raw, reflectsReduced M raw (reads.symm ▸ word.property)⟩
  exact ⟨old, Subtype.ext ((compare_words M old).trans reads)⟩

/-- Adjoining the unmarked terminal gives a strict isomorphism of the actual
    reduced hammock simplicial sets at every pair of old endpoints. -/
noncomputable def compareInverse (X Y : C.Obj) : Inverse (E := Simplicial.category) (compare M X Y) := by
  let recover {n} (word : (mappingSpace (marking M) (some X) (some Y)).grade n) :=
    Classical.choose (compare_surj M X Y n word)
  have reads {n} (word : (mappingSpace (marking M) (some X) (some Y)).grade n) :
      (compare M X Y).apply (recover word) = word := Classical.choose_spec (compare_surj M X Y n word)
  let inverse : Simplicial.Map (mappingSpace (marking M) (some X) (some Y)) (mappingSpace M X Y) :=
    ⟨recover, fun shape word => compare_inj M X Y _ ((reads _).trans
      (((compare M X Y).natural shape (recover word)).trans
        (congrArg ((mappingSpace (marking M) (some X) (some Y)).restrict shape) (reads word))).symm)⟩
  exact ⟨inverse, Simplicial.Map.ext (fun word => compare_inj M X Y _ (reads ((compare M X Y).apply word))),
    Simplicial.Map.ext reads⟩

end AdjoinTerminal
end SyntacticCwF.Hammock
