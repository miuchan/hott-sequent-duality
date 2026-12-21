import SyntacticCwFHammockSuccessorRealization

namespace SyntacticCwF.Hammock

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)
open RoofNerves
open NatCubical.Glue.Sections.SignatureSimplicialRealization (Simplicial)

universe u v

section Word

variable {C D : SortCategory.{u,u}} {M : Marking C} (N : Marking D) (F : Functor C D)
  (keeps : ∀ {X Y} (f : C.Hom X Y), M.weak f → N.weak (F.map f))
  (objects : Function.Injective F.obj)
  (arrows : ∀ {X Y}, Function.Injective (@F.map X Y))

namespace Word

include arrows in
private theorem edge_injective {X Y : C.Obj} {d : Direction} :
    Function.Injective (fun (a : Edge M d X Y) => Edge.map M N F keeps a) := by
  cases d
  · exact arrows
  · intro a b same
    exact Subtype.ext (arrows (congrArg Subtype.val same))

include objects arrows

/-- No original word coordinate is identified by an injective-on-objects
    faithful functor. In particular, a change of marking with identity
    underlying functor is injective on unreduced words. -/
theorem map_injective {X Y : C.Obj} :
    Function.Injective (fun w : Word M X Y => w.map N F keeps) := by
  intro first
  induction first with
  | nil =>
    intro next same
    cases next
    · rfl
    · cases same
  | cons direction arrow tail ih =>
    intro next same
    cases next with
    | nil => cases same
    | cons direction' arrow' tail' =>
      have read := Word.cons.inj same
      have middle := objects read.1
      have sign := read.2.1
      cases middle
      cases sign
      have first := edge_injective N F keeps (@arrows) (eq_of_heq read.2.2.1)
      have rest := ih (eq_of_heq read.2.2.2)
      cases first
      cases rest
      rfl

private theorem mappedUnit {X Y : C.Obj} {d : Direction} (f : Edge M d X Y)
    (found : (Edge.map M N F keeps f).IsUnit) : f.IsUnit := by
  obtain ⟨same, unit⟩ := found
  have endpoints := objects same
  cases endpoints
  exact ⟨rfl, heq_of_eq (edge_injective N F keeps (@arrows)
    ((eq_of_heq unit).trans (Edge.map_identity M N F keeps d X).symm))⟩

private theorem reflectUnit {X Y : C.Obj} (word : Word M X Y)
    (unit : (word.map N F keeps).HasUnit) : word.HasUnit := by
  induction word with
  | nil => exact unit
  | cons d f rest ih =>
    rcases unit with first | next
    · exact .inl (mappedUnit N F keeps objects (@arrows) f first)
    · exact .inr (ih next)

/-- No extra reductions appear after applying an injective-on-objects
    faithful functor to an originally reduced word. -/
theorem reduced_map {X Y : C.Obj} {word : Word M X Y} (normal : word.IsReduced) :
    (word.map N F keeps).IsReduced := by
  have parts := (isReduced_iff word).mp normal
  exact (isReduced_iff _).mpr ⟨(alternating_map N F keeps word).mpr parts.1,
    fun unit => parts.2 (reflectUnit N F keeps objects (@arrows) word unit)⟩

end Word
end Word

section Columns

variable {C D : SortCategory.{u,u}} (M : Marking C) (N : Marking D) (F : Functor C D)
  (keeps : ∀ {X Y} (f : C.Hom X Y), M.weak f → N.weak (F.map f))
  (objects : Function.Injective F.obj)
  (arrows : ∀ {X Y}, Function.Injective (@F.map X Y))

include arrows in
private theorem reflectMapHEq {A B A' B' : C.Obj} (source : A = A') (target : B = B')
    {p : C.Hom A B} {q : C.Hom A' B'} (same : HEq (F.map p) (F.map q)) :
    HEq p q := by
  cases source
  cases target
  exact heq_of_eq (arrows (eq_of_heq same))

private theorem functorMapHEq {J : SortCategory.{v,v}} {E : SortCategory.{u,u}} {p q : Functor J E} (same : p = q)
    {i j : J.Obj} (f : J.Hom i j) : HEq (p.map f) (q.map f) := by
  cases same
  rfl

include objects arrows

private theorem forward_objects (n : Nat) :
    Function.Injective (Column.mapFunctor N F keeps n).obj := by
  intro a b same
  have raw := congrArg Column.diagram same
  have here (i : Fin (n+1)) : a.diagram.obj i = b.diagram.obj i :=
    objects (congrArg (fun d => d.obj i) raw)
  apply Column.ext
  refine Functor.ext_pointwise here ?_
  intro i j f
  exact reflectMapHEq F (@arrows) (here i) (here j) (functorMapHEq raw f)

omit objects in
private theorem forward_arrows (n : Nat) {X Y : Column M n} :
    Function.Injective (@(Column.mapFunctor N F keeps n).map X Y) := by
  intro a b reads
  exact Column.hom_ext fun i => arrows (congrArg (fun m => m.component i) reads)

omit objects arrows in
private theorem retagReduced {C : SortCategory.{u,u}} {M : Marking C}
    {X Y X' Y' : C.Obj} (left : X = X') (right : Y = Y')
    {a : Word M X Y} {b : Word M X' Y'} (same : HEq a b) (normal : a.IsReduced) : b.IsReduced := by
  cases left
  cases right
  cases eq_of_heq same
  exact normal

/-- Mapping an actual reduced hammock by an injective-on-objects
    faithful marked functor retains the complete unreduced chart.
    No identity column is created. -/
theorem degree_reads {n : Nat} {X Y : C.Obj} (w : Grade M n X Y) :
    ((mapMappingSpace N F keeps X Y).apply w).val =
      LengthFiltration.mappedWord M N F keeps X Y w.val := by
  let before := LengthFiltration.mappedWord M N F keeps X Y w.val
  have normal := Word.reduced_map (Column.marking N n) (Column.mapFunctor N F keeps n)
    (fun _ good => Column.map_marked N F keeps good) (forward_objects M N F keeps objects (@arrows) n)
    (fun {_ _} => forward_arrows M N F keeps (@arrows) n) w.property
  have reduced : before.IsReduced :=
    retagReduced (Column.map_constant N F keeps n X) (Column.map_constant N F keeps n Y)
      (LengthFiltration.mappedWord_heq M N F keeps X Y w.val).symm normal
  have reads := LengthFiltration.mapped_reduce M N F keeps X Y w.val
  rw [Word.reduce_reduced w, Word.reduce_reduced (⟨before, reduced⟩ : Grade N n (F.obj X) (F.obj Y))] at reads
  exact congrArg Subtype.val reads

/-- Widening marks with the identity underlying functor, and more
    generally a faithful injection on objects, gives a degreewise
    monomorphism of the full unreplaced reduced hammock. -/
theorem degree_injective (X Y : C.Obj) (n : Nat) :
    Function.Injective ((mapMappingSpace N F keeps X Y).apply (n := n)) := by
  intro first next same
  apply Subtype.ext
  apply Word.map_injective (Column.marking N n) (Column.mapFunctor N F keeps n)
    (fun _ good => Column.map_marked N F keeps good) (forward_objects M N F keeps objects (@arrows) n)
    (fun {_ _} => forward_arrows M N F keeps (@arrows) n)
  have chart := (degree_reads M N F keeps objects (@arrows) first).symm.trans
    ((congrArg Subtype.val same).trans (degree_reads M N F keeps objects (@arrows) next))
  exact eq_of_heq ((LengthFiltration.mappedWord_heq M N F keeps X Y first.val).symm.trans
    ((heq_of_eq chart).trans (LengthFiltration.mappedWord_heq M N F keeps X Y next.val)))

omit objects arrows in
private theorem lengthHEq {C : SortCategory.{u,u}} {M : Marking C}
    {X Y X' Y' : C.Obj} (left : X = X') (right : Y = Y')
    {a : Word M X Y} {b : Word M X' Y'} (same : HEq a b) : a.length = b.length := by
  cases left
  cases right
  exact congrArg Word.length (eq_of_heq same)

/-- The same comparison preserves every horizontal length exactly. -/
theorem degree_length {n : Nat} {X Y : C.Obj} (w : Grade M n X Y) :
    ((mapMappingSpace N F keeps X Y).apply w).val.length = w.val.length :=
  (congrArg Word.length (degree_reads M N F keeps objects (@arrows) w)).trans
    ((lengthHEq (Column.map_constant N F keeps n X).symm (Column.map_constant N F keeps n Y).symm
      (LengthFiltration.mappedWord_heq M N F keeps X Y w.val)).trans (Word.length_map _ _ _ _))

end Columns
end SyntacticCwF.Hammock
