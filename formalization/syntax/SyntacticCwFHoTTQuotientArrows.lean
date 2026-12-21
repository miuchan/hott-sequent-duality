import SyntacticCwFHoTTRawEquality
import SyntacticCwFHoTTPathInduction

namespace SyntacticCwF.HoTTComprehension.Conversion

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Functor)
open HoTTRaw (SubstitutionEquation checkedTermEquation)

variable {X Y Z : TelescopeContext}

def arrowSetoid (X Y : TelescopeContext) : Setoid (Hom X Y) where
  r f g := SubstitutionEquation f.val g.val
  iseqv := ⟨fun f i => .refl (f.val i), fun same i => .symm (same i), fun first next i => .trans (first i) (next i)⟩

abbrev Arrow (X Y : TelescopeContext) := Quotient (arrowSetoid X Y)

def classOf (f : Hom X Y) : Arrow X Y := Quotient.mk _ f

theorem class_eq_iff {f g : Hom X Y} : classOf f = classOf g ↔ SubstitutionEquation f.val g.val :=
  ⟨fun same => Quotient.exact (s := arrowSetoid X Y) same, fun same => Quotient.sound (s := arrowSetoid X Y) same⟩

def comp (first : Arrow X Y) (next : Arrow Y Z) : Arrow X Z :=
  Quotient.liftOn₂ first next (fun f g => classOf (thenDo f g)) fun _ _ _ _ firstEq nextEq =>
    class_eq_iff.mpr fun position => (nextEq position).substitute_congr firstEq

/-- Well-formed written objects and typed representatives with componentwise
    raw conversion on parallel arrows. -/
def quotient : SortCategory where
  Obj := TelescopeContext
  Hom := Arrow
  id X := classOf (identity X)
  thenDo := comp
  id_then arrow := Quotient.inductionOn arrow fun f => congrArg classOf (contexts.id_then f)
  then_id arrow := Quotient.inductionOn arrow fun f => congrArg classOf (contexts.then_id f)
  assoc first next last := Quotient.inductionOn₃ first next last fun f g h => congrArg classOf (contexts.assoc f g h)

def intoQuotient : Functor contexts quotient where
  obj := id
  map := classOf
  map_id _ := rfl
  map_comp _ _ := rfl

theorem same_of_checked {f g : Hom X Y} (equations : CoordinatesEqual f g) : classOf f = classOf g :=
  class_eq_iff.mpr fun position => checkedTermEquation (equations position)

/-- A written strict square for a checked path eliminator has a strict
    lift in the arrow quotient. -/
theorem displayLift {X B : TelescopeContext} {P : ContextPath contexts X} (elimination : PathElimination P)
    (R : TypeAt B) (upper : Hom X (extend R)) (lower : Hom P.total B)
    (square : thenDo upper (project R) = thenDo P.refl lower) :
    ∃ diagonal : Arrow P.total (extend R),
      comp diagonal (classOf (project R)) = classOf lower ∧ comp (classOf P.refl) diagonal = classOf upper := by
  obtain ⟨lifted, lowerRead, upperRead⟩ := elimination.displayLift R upper lower square
  exact ⟨classOf lifted, congrArg classOf lowerRead, same_of_checked upperRead⟩

theorem relative_displayLift {Γ B : TelescopeContext} (A : TypeAt Γ) (R : TypeAt B)
    (upper : Hom (extend A) (extend R)) (lower : Hom (pathContext A) B)
    (square : thenDo upper (project R) = thenDo (relativePath A).refl lower) :
    ∃ diagonal : Arrow (pathContext A) (extend R),
      comp diagonal (classOf (project R)) = classOf lower ∧ comp (classOf (relativePath A).refl) diagonal = classOf upper :=
  displayLift (relativeElimination A) R upper lower square

end SyntacticCwF.HoTTComprehension.Conversion
