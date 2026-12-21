import SyntacticCwFHammockMovingRoofs
import SyntacticCwFHammockHorizontalSubcomplex
import SyntacticCwFHammockTimedColumns

namespace SyntacticCwF.Hammock.MovingRoofComparisons

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Transformation)
open RoofNerves
open NatCubical.Glue.Sections.SignatureSimplicialRealization (Simplicial)

universe u
noncomputable section

variable {J C : SortCategory.{u,u}} (V : Marking C)
  (leftEnd rightEnd : Functor J C)
local infixr:70 " ≫ " => C.thenDo

/-- A diagram of two-column roofs over the two prescribed exterior
    diagrams. The strong mark is required on each left leg only. -/
structure Family where
  apex : Functor J C
  cover : Transformation apex leftEnd
  exit : Transformation apex rightEnd
  strong : ∀ i, V.weak (cover.component i)

structure Refinement (first next : Family V leftEnd rightEnd) where
  move : Transformation first.apex next.apex
  cover : ∀ i, move.component i ≫ next.cover.component i = first.cover.component i
  exit : ∀ i, move.component i ≫ next.exit.component i = first.exit.component i

variable (K : Marking J) (M : Marking C)
  (includeMark : ∀ {A B} (f : C.Hom A B), V.weak f → M.weak f)
  (cancel : ∀ {A B D} (f : C.Hom A B) (g : C.Hom B D), M.weak g → M.weak (C.thenDo f g) → M.weak f)
  (leftMarked : ∀ {A B} (f : J.Hom A B), K.weak f → M.weak (leftEnd.map f))
  (rightMarked : ∀ {A B} (f : J.Hom A B), K.weak f → M.weak (rightEnd.map f))
  (first next : Family V leftEnd rightEnd) (refineRoof : Refinement V leftEnd rightEnd first next)

theorem apexMarked
    (keep : ∀ {A B} (f : C.Hom A B), V.weak f → M.weak f)
    (cancelThis : ∀ {A B D} (f : C.Hom A B) (g : C.Hom B D), M.weak g → M.weak (C.thenDo f g) → M.weak f)
    (keepLeft : ∀ {A B} (f : J.Hom A B), K.weak f → M.weak (leftEnd.map f))
    (family : Family V leftEnd rightEnd) {a b : J.Obj} (f : J.Hom a b)
    (mark : K.weak f) : M.weak (family.apex.map f) := by
  have both : M.weak (C.thenDo (family.cover.component a) (leftEnd.map f)) :=
    M.compose (keep _ (family.strong a)) (keepLeft f mark)
  have reads : M.weak (C.thenDo (family.apex.map f) (family.cover.component b)) :=
    (family.cover.natural f).symm ▸ both
  exact cancelThis (family.apex.map f) (family.cover.component b) (keep _ (family.strong b)) reads

private theorem moveMarked
    (keep : ∀ {A B} (f : C.Hom A B), V.weak f → M.weak f)
    (cancelThis : ∀ {A B D} (f : C.Hom A B) (g : C.Hom B D), M.weak g → M.weak (C.thenDo f g) → M.weak f)
    (i : J.Obj) : M.weak (refineRoof.move.component i) := by
  have both : M.weak (C.thenDo (refineRoof.move.component i) (next.cover.component i)) :=
    (refineRoof.cover i).symm ▸ keep _ (first.strong i)
  exact cancelThis (refineRoof.move.component i) (next.cover.component i) (keep _ (next.strong i)) both

section Columns

variable {n : Nat} (input : Column K n)

abbrev before := Column.mapColumn M leftEnd leftMarked input
abbrev after := Column.mapColumn M rightEnd rightMarked input

private abbrev timed (time : Nerve.OrdinalMap n 1) :=
  TimedColumns.column K M first.apex next.apex refineRoof.move
    (apexMarked V leftEnd rightEnd K M includeMark cancel leftMarked first)
    (apexMarked V leftEnd rightEnd K M includeMark cancel leftMarked next)
    (moveMarked V leftEnd rightEnd M first next refineRoof includeMark cancel) time input

private abbrev toLast (time : Nerve.OrdinalMap n 1) :=
  TimedColumns.toLast K M first.apex next.apex refineRoof.move
    (apexMarked V leftEnd rightEnd K M includeMark cancel leftMarked first)
    (apexMarked V leftEnd rightEnd K M includeMark cancel leftMarked next)
    (moveMarked V leftEnd rightEnd M first next refineRoof includeMark cancel) time input

def coverColumn (family : Family V leftEnd rightEnd) :
    Column.Hom (Column.mapColumn M family.apex (apexMarked V leftEnd rightEnd K M includeMark cancel leftMarked family) input)
      (before leftEnd K M leftMarked input) where
  component i := family.cover.component (input.diagram.obj i)
  natural f := family.cover.natural (input.diagram.map f)

def exitColumn (family : Family V leftEnd rightEnd) :
    Column.Hom (Column.mapColumn M family.apex (apexMarked V leftEnd rightEnd K M includeMark cancel leftMarked family) input)
      (after rightEnd K M rightMarked input) where
  component i := family.exit.component (input.diagram.obj i)
  natural f := family.exit.natural (input.diagram.map f)

include includeMark cancel leftMarked in
private theorem timedStrong (time : Nerve.OrdinalMap n 1) (i : Fin (n+1)) :
    V.weak ((Column.thenDo (toLast V leftEnd rightEnd K M includeMark cancel leftMarked first next refineRoof input time)
      (coverColumn V leftEnd rightEnd K M includeMark cancel leftMarked input next)).component i) :=
  TimedColumns.toLast_component_cases K M first.apex next.apex refineRoof.move
    (apexMarked V leftEnd rightEnd K M includeMark cancel leftMarked first)
    (apexMarked V leftEnd rightEnd K M includeMark cancel leftMarked next)
    (moveMarked V leftEnd rightEnd M first next refineRoof includeMark cancel) time input i
    (fun {_} f => V.weak (f ≫ next.cover.component (input.diagram.obj i)))
    ((refineRoof.cover (input.diagram.obj i)).symm ▸ first.strong (input.diagram.obj i))
    ((C.id_then _).symm ▸ next.strong (input.diagram.obj i))

/-- The timed two-column roof retains the prescribed moving exterior
    diagrams and a strong backward leg at every time. -/
def timedWord (time : Nerve.OrdinalMap n 1) :
    Word (Column.marking M n) (before leftEnd K M leftMarked input) (after rightEnd K M rightMarked input) :=
  let selected := toLast V leftEnd rightEnd K M includeMark cancel leftMarked first next refineRoof input time
  .cons .backward
    ⟨Column.thenDo selected (coverColumn V leftEnd rightEnd K M includeMark cancel leftMarked input next),
      fun i => includeMark _ (timedStrong V leftEnd rightEnd K M includeMark cancel leftMarked first next refineRoof input time i)⟩
    (.cons .forward (Column.thenDo selected (exitColumn V leftEnd rightEnd K M includeMark cancel leftMarked rightMarked input next))
      (.nil _))

theorem timedWord_strong (time : Nerve.OrdinalMap n 1) :
    HorizontalReplacement.strongBackwards M (V := V.weak)
      (timedWord V leftEnd rightEnd K M includeMark cancel leftMarked rightMarked first next refineRoof input time) :=
  ⟨timedStrong V leftEnd rightEnd K M includeMark cancel leftMarked first next refineRoof input time, trivial⟩

def word (family : Family V leftEnd rightEnd) :
    Word (Column.marking M n) (before leftEnd K M leftMarked input) (after rightEnd K M rightMarked input) :=
  .cons .backward ⟨coverColumn V leftEnd rightEnd K M includeMark cancel leftMarked input family,
    fun i => includeMark _ (family.strong (input.diagram.obj i))⟩
    (.cons .forward (exitColumn V leftEnd rightEnd K M includeMark cancel leftMarked rightMarked input family) (.nil _))

private theorem wordHEq {A B D D' : Column M n} {left : Edge (Column.marking M n) .backward A D}
    {left' : Edge (Column.marking M n) .backward A D'}
    {right : Column.Hom D B} {right' : Column.Hom D' B}
    (apex : D = D') (head : HEq left.val left'.val) (tail : HEq right right') :
    Word.cons (M := Column.marking M n) .backward left (.cons .forward right (Word.nil (M := Column.marking M n) B)) =
      Word.cons (M := Column.marking M n) .backward left' (.cons .forward right' (Word.nil (M := Column.marking M n) B)) := by
  cases apex
  have headEq : left = left' := Subtype.ext (eq_of_heq head)
  cases headEq
  cases eq_of_heq tail
  rfl

theorem timedWord_zero :
    timedWord V leftEnd rightEnd K M includeMark cancel leftMarked rightMarked first next refineRoof input (Nerve.constantTime n false) =
      word V leftEnd rightEnd K M includeMark cancel leftMarked rightMarked input first := by
  have apex : timed V leftEnd rightEnd K M includeMark cancel leftMarked first next refineRoof input (Nerve.constantTime n false) =
      Column.mapColumn M first.apex (apexMarked V leftEnd rightEnd K M includeMark cancel leftMarked first) input :=
    Column.ext (Nerve.homotopy_zero refineRoof.move input.diagram)
  apply wordHEq M apex
  · exact Column.hom_heq apex rfl (fun i => heq_of_eq (refineRoof.cover (input.diagram.obj i)))
  · exact Column.hom_heq apex rfl (fun i => heq_of_eq (refineRoof.exit (input.diagram.obj i)))

theorem timedWord_one :
    timedWord V leftEnd rightEnd K M includeMark cancel leftMarked rightMarked first next refineRoof input (Nerve.constantTime n true) =
      word V leftEnd rightEnd K M includeMark cancel leftMarked rightMarked input next := by
  have apex : timed V leftEnd rightEnd K M includeMark cancel leftMarked first next refineRoof input (Nerve.constantTime n true) =
      Column.mapColumn M next.apex (apexMarked V leftEnd rightEnd K M includeMark cancel leftMarked next) input :=
    Column.ext (Nerve.homotopy_one refineRoof.move input.diagram)
  apply wordHEq M apex
  · exact Column.hom_heq apex rfl (fun _ => heq_of_eq (C.id_then _))
  · exact Column.hom_heq apex rfl (fun _ => heq_of_eq (C.id_then _))

/-- The whole timed comparison reads the same original roofs at
    every restriction, including faces mixing the two chosen rows. -/
theorem timedWord_restrict {m : Nat} (time : Nerve.OrdinalMap n 1) (shape : Nerve.OrdinalMap m n) :
    (timedWord V leftEnd rightEnd K M includeMark cancel leftMarked rightMarked first next refineRoof input time).map
      (Column.marking M m) (Column.restrictFunctor M shape) (fun _ mark => Column.restrict_marked shape mark) =
    timedWord V leftEnd rightEnd K M includeMark cancel leftMarked rightMarked first next refineRoof
      (input.restrict shape) (shape.comp time) := rfl

end Columns
section Framed

variable (A B : C.Obj)

structure Context (n : Nat) where
  core : Column K n
  preceding : Word (Column.marking M n) (Column.constant M n A) (before leftEnd K M leftMarked core)
  following : Word (Column.marking M n) (after rightEnd K M rightMarked core) (Column.constant M n B)
  precedingStrong : HorizontalReplacement.strongBackwards M (V := V.weak) preceding
  followingStrong : HorizontalReplacement.strongBackwards M (V := V.weak) following

private abbrev restriction {m n : Nat} (shape : Nerve.OrdinalMap m n)
    {A B : Column M n} (w : Word (Column.marking M n) A B) :=
  w.map (Column.marking M m) (Column.restrictFunctor M shape) (fun _ mark => Column.restrict_marked shape mark)

def restrictContext {m n : Nat} (shape : Nerve.OrdinalMap m n)
    (c : Context V leftEnd rightEnd K M leftMarked rightMarked A B n) :
    Context V leftEnd rightEnd K M leftMarked rightMarked A B m :=
  ⟨c.core.restrict shape, restriction M shape c.preceding, restriction M shape c.following,
    HorizontalReplacement.restrictStrong M V shape c.preceding c.precedingStrong,
    HorizontalReplacement.restrictStrong M V shape c.following c.followingStrong⟩

private theorem contextExt {n : Nat} {a b : Context V leftEnd rightEnd K M leftMarked rightMarked A B n}
    (core : a.core = b.core) (preceding : HEq a.preceding b.preceding) (following : HEq a.following b.following) :
    a = b := by
  cases a
  cases b
  cases core
  cases preceding
  cases following
  rfl

private theorem restriction_comp {l m n : Nat} (first : Nerve.OrdinalMap l m) (next : Nerve.OrdinalMap m n)
    {A B : Column M n} (w : Word (Column.marking M n) A B) :
    restriction M first (restriction M next w) = restriction M (first.comp next) w :=
  Word.map_comp (Column.marking M m) (Column.marking M l) (Column.restrictFunctor M next) (Column.restrictFunctor M first)
    (fun _ mark => Column.restrict_marked next mark) (fun _ mark => Column.restrict_marked first mark) w

/-- The prescribed roof diagram moves inside arbitrary labelled
    original hammock contexts. -/
def contexts : Simplicial.{u} where
  grade n := Context V leftEnd rightEnd K M leftMarked rightMarked A B n
  restrict := restrictContext V leftEnd rightEnd K M leftMarked rightMarked A B
  ident c := contextExt V leftEnd rightEnd K M leftMarked rightMarked A B rfl
    (heq_of_eq (Word.map_identity c.preceding)) (heq_of_eq (Word.map_identity c.following))
  comp f g c := contextExt V leftEnd rightEnd K M leftMarked rightMarked A B rfl
    (heq_of_eq (restriction_comp M f g c.preceding)) (heq_of_eq (restriction_comp M f g c.following))

def framedWord {n : Nat} (c : Context V leftEnd rightEnd K M leftMarked rightMarked A B n)
    (middle : Word (Column.marking M n) (before leftEnd K M leftMarked c.core) (after rightEnd K M rightMarked c.core)) :
    (rawMappingSpace M A B).grade n :=
  c.preceding.append (middle.append c.following)

theorem framedStrong {n : Nat} (c : Context V leftEnd rightEnd K M leftMarked rightMarked A B n)
    {middle : Word (Column.marking M n) (before leftEnd K M leftMarked c.core) (after rightEnd K M rightMarked c.core)}
    (middleStrong : HorizontalReplacement.strongBackwards M (V := V.weak) middle) :
    HorizontalReplacement.strongBackwards M (V := V.weak)
      (framedWord V leftEnd rightEnd K M leftMarked rightMarked A B c middle) :=
  HorizontalReplacement.append_strong M V _ _ c.precedingStrong
    (HorizontalReplacement.append_strong M V _ _ middleStrong c.followingStrong)

theorem framed_restrict {m n : Nat} (shape : Nerve.OrdinalMap m n)
    (c : Context V leftEnd rightEnd K M leftMarked rightMarked A B n)
    (middle : Word (Column.marking M n) (before leftEnd K M leftMarked c.core) (after rightEnd K M rightMarked c.core)) :
    restriction M shape (framedWord V leftEnd rightEnd K M leftMarked rightMarked A B c middle) =
      framedWord V leftEnd rightEnd K M leftMarked rightMarked A B
        (restrictContext V leftEnd rightEnd K M leftMarked rightMarked A B shape c) (restriction M shape middle) :=
  (Word.map_append (Column.marking M m) (Column.restrictFunctor M shape)
      (fun _ mark => Column.restrict_marked shape mark) c.preceding (middle.append c.following)).trans
    (congrArg (restriction M shape c.preceding).append
      (Word.map_append (Column.marking M m) (Column.restrictFunctor M shape)
        (fun _ mark => Column.restrict_marked shape mark) middle c.following))

def framed (family : Family V leftEnd rightEnd) :
    Simplicial.Map (contexts V leftEnd rightEnd K M leftMarked rightMarked A B)
      (HorizontalReplacement.horizontalSubcomplex M V A B).domain where
  apply c := ⟨Word.reduce (framedWord V leftEnd rightEnd K M leftMarked rightMarked A B c
      (word V leftEnd rightEnd K M includeMark cancel leftMarked rightMarked c.core family)),
    HorizontalReplacement.reduce_strong M V _
      (framedStrong V leftEnd rightEnd K M leftMarked rightMarked A B c ⟨fun i => family.strong (c.core.diagram.obj i), trivial⟩)⟩
  natural shape c := Subtype.ext
    ((congrArg Word.reduce (framed_restrict V leftEnd rightEnd K M leftMarked rightMarked A B shape c
        (word V leftEnd rightEnd K M includeMark cancel leftMarked rightMarked c.core family))).symm.trans
      (restrict_word M shape (framedWord V leftEnd rightEnd K M leftMarked rightMarked A B c
        (word V leftEnd rightEnd K M includeMark cancel leftMarked rightMarked c.core family))).symm)

/-- A strict comparison of strong roofs gives an actual simplicial
    homotopy inside the stronger-horizontal subcomplex, in arbitrary
    exterior contexts and moving original vertical diagrams. -/
def framedComparison :
    Simplicial.Homotopy (framed V leftEnd rightEnd K M includeMark cancel leftMarked rightMarked A B first)
      (framed V leftEnd rightEnd K M includeMark cancel leftMarked rightMarked A B next) where
  value c time := ⟨Word.reduce (framedWord V leftEnd rightEnd K M leftMarked rightMarked A B c
      (timedWord V leftEnd rightEnd K M includeMark cancel leftMarked rightMarked first next refineRoof c.core time)),
    HorizontalReplacement.reduce_strong M V _
      (framedStrong V leftEnd rightEnd K M leftMarked rightMarked A B c
        (timedWord_strong V leftEnd rightEnd K M includeMark cancel leftMarked rightMarked first next refineRoof c.core time))⟩
  zero c := Subtype.ext (congrArg (fun w => Word.reduce (framedWord V leftEnd rightEnd K M leftMarked rightMarked A B c w))
    (timedWord_zero V leftEnd rightEnd K M includeMark cancel leftMarked rightMarked first next refineRoof c.core))
  one c := Subtype.ext (congrArg (fun w => Word.reduce (framedWord V leftEnd rightEnd K M leftMarked rightMarked A B c w))
    (timedWord_one V leftEnd rightEnd K M includeMark cancel leftMarked rightMarked first next refineRoof c.core))
  natural shape c time := Subtype.ext <|
    ((congrArg (fun w => Word.reduce
        (framedWord V leftEnd rightEnd K M leftMarked rightMarked A B (restrictContext V leftEnd rightEnd K M leftMarked rightMarked A B shape c) w))
      (timedWord_restrict V leftEnd rightEnd K M includeMark cancel leftMarked rightMarked first next refineRoof c.core time shape)).symm).trans
      ((congrArg Word.reduce (framed_restrict V leftEnd rightEnd K M leftMarked rightMarked A B shape c
          (timedWord V leftEnd rightEnd K M includeMark cancel leftMarked rightMarked first next refineRoof c.core time))).symm.trans
        (restrict_word M shape (framedWord V leftEnd rightEnd K M leftMarked rightMarked A B c
          (timedWord V leftEnd rightEnd K M includeMark cancel leftMarked rightMarked first next refineRoof c.core time))).symm)

end Framed

end
end SyntacticCwF.Hammock.MovingRoofComparisons
