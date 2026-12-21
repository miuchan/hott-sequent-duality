import SyntacticCwFHammockReduction

namespace SyntacticCwF.Hammock.IdentitySeamReduction

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)

universe u v
variable {C : SortCategory.{u,v}} (M : Marking C) {P B Q T : C.Obj}

/-- The actual three slots around a padded backward seam. -/
def word (first : C.Hom P B) (middle : Edge M .backward B Q) (last : C.Hom Q T) : Word M P T :=
  Word.cons (M := M) (X := P) (Y := B) (Z := T) .forward first
    (Word.cons (M := M) (X := B) (Y := Q) (Z := T) .backward middle
      (Word.cons (M := M) (X := Q) (Y := T) (Z := T) .forward last (Word.nil (M := M) T)))

/-- The forward arrow after the idle backward slot is removed. -/
def merged (first : C.Hom P B) (last : C.Hom Q T) (same : B = Q) : Word M P T :=
  Word.cons (M := M) (X := P) (Y := T) (Z := T) .forward
    (C.thenDo first (same.symm ▸ last)) (Word.nil (M := M) T)

/-- Removing an idle backward slot and fusing the two forward arrows
    is a literal reduction path in the original hammock word. -/
theorem steps (first : C.Hom P B) (middle : Edge M .backward B Q) (last : C.Hom Q T) (same : B = Q)
    (identity : HEq middle.val (C.id Q)) : Word.Steps (word M first middle last) (merged M first last same) := by
  cases same
  have equal : middle = Edge.identity M .backward B := Subtype.ext (eq_of_heq identity)
  cases equal
  exact .more (.inside (M := M) (direction := .forward) first (.drop .backward _)) (.single (.fuse (M := M) (direction := .forward) first last _))

/-- The reduction is valid after inserting arbitrary literal
    prefixes and suffixes around the same pair of cuts. -/
theorem framed {X Y : C.Obj} (preceding : Word M X P) (suffix : Word M T Y)
    (first : C.Hom P B) (middle : Edge M .backward B Q) (last : C.Hom Q T) (same : B = Q)
    (identity : HEq middle.val (C.id Q)) :
    Word.reduce (preceding.append ((word M first middle last).append suffix)) =
      Word.reduce (preceding.append ((merged M first last same).append suffix)) :=
  Word.reduce_eq_of_steps (((steps M first middle last same identity).append_right suffix).append_left preceding)

end SyntacticCwF.Hammock.IdentitySeamReduction
