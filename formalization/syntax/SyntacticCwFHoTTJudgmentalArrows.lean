import SyntacticCwFHoTTPathInduction

namespace SyntacticCwF.HoTTComprehension

open HoTTJudgments (HasTerm TermEquality TypeEquality lookup_formed weaken_snoc)
open RawBinders (Expr)

variable {X Y Z : TelescopeContext}

theorem coordinate_typed (f : Hom X Y) (i : Fin Y.size) :
    HasTerm X.written (f.val i) ((Y.written.lookup i).substitute f.val) :=
  (HasTerm.var i Y.formed).substitute f.property

namespace CoordinatesEqual

variable {f g h : Hom X Y}

theorem refl (f : Hom X Y) : CoordinatesEqual f f := fun i => .refl (coordinate_typed f i)

/-- Reindexing a formed family along judgmentally equal tuples gives a
    judgmental equality of types in the original target context. -/
theorem typeEquality (equality : CoordinatesEqual f g) (A : TypeAt Y) :
    TypeEquality X.written (pullType A f).val (pullType A g).val :=
  .congruentSubstitute A.property f.property g.property equality

theorem termEquality (equality : CoordinatesEqual f g) {A : TypeAt Y} (a : TermAt A) :
    TermEquality X.written (pullTerm f a).val (pullTerm g a).val (pullType A f).val :=
  .congruentSubstitute A.property a.property f.property g.property equality

theorem symm (equality : CoordinatesEqual f g) : CoordinatesEqual g f := fun i =>
  (equality i).symm.convert (equality.typeEquality ⟨Y.written.lookup i, lookup_formed Y.formed i⟩)

theorem trans (first : CoordinatesEqual f g) (next : CoordinatesEqual g h) : CoordinatesEqual f h := fun i =>
  (first i).trans ((next i).convert (first.typeEquality ⟨Y.written.lookup i, lookup_formed Y.formed i⟩).symm)

theorem postcompose (equality : CoordinatesEqual f g) (next : Hom Y Z) :
    CoordinatesEqual (thenDo f next) (thenDo g next) := by
  intro i
  let A : TypeAt Y := pullType ⟨Z.written.lookup i, lookup_formed Z.formed i⟩ next
  have read := equality.termEquality (A := A) ⟨next.val i, coordinate_typed next i⟩
  have result : (pullType A f).val = (Z.written.lookup i).substitute (thenDo f next).val :=
    Expr.substitute_comp next.val f.val (Z.written.lookup i)
  exact result ▸ read

theorem comp {next next' : Hom Y Z} (first : CoordinatesEqual f g) (last : CoordinatesEqual next next') :
    CoordinatesEqual (thenDo f next) (thenDo g next') :=
  (first.postcompose next).trans (last.pull g)

/-- Pairing depends only on the equalities of the previous tuple and the
    new member, compared after conversion to the first tuple's family. -/
theorem pair {A : TypeAt Y} {a : TermAt (pullType A f)} {b : TermAt (pullType A g)}
    (base : CoordinatesEqual f g) (last : TermEquality X.written a.val b.val (pullType A f).val) :
    CoordinatesEqual (HoTTComprehension.pair A f a) (HoTTComprehension.pair A g b) := by
  intro i
  refine Fin.cases ?_ (fun previous => ?_) i
  · change TermEquality X.written a.val b.val ((HoTTJudgments.weaken A.val).substitute (f.val.snoc a.val))
    rw [weaken_snoc]
    exact last
  · change TermEquality X.written (f.val previous) (g.val previous)
      ((HoTTJudgments.weaken (Y.written.lookup previous)).substitute (f.val.snoc a.val))
    rw [weaken_snoc]
    exact base previous

/-- The old coordinates and the generic member determine judgmental
    equality of maps into a dependent extension. -/
theorem extension_ext (A : TypeAt Y) {f g : Hom X (extend A)}
    (base : CoordinatesEqual (thenDo f (project A)) (thenDo g (project A)))
    (last : TermEquality X.written (member A f).val (member A g).val (pullType A (thenDo f (project A))).val) :
    CoordinatesEqual f g := by
  have compared := base.pair last
  rw [member_pair, member_pair] at compared
  exact compared

theorem member_congr (A : TypeAt Y) {f g : Hom X (extend A)} (equality : CoordinatesEqual f g) :
    TermEquality X.written (member A f).val (member A g).val (pullType A (thenDo f (project A))).val := by
  have read := equality (0 : Fin (Y.size+1))
  change TermEquality X.written (f.val (0 : Fin (Y.size+1))) (g.val (0 : Fin (Y.size+1)))
    ((HoTTJudgments.weaken A.val).substitute f.val) at read
  rw [← HoTTJudgments.substitute_projection A.val, Expr.substitute_comp] at read
  exact read

end CoordinatesEqual

namespace Judgmental

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Functor)

def arrowSetoid (X Y : TelescopeContext) : Setoid (Hom X Y) where
  r := CoordinatesEqual
  iseqv := ⟨CoordinatesEqual.refl, CoordinatesEqual.symm, CoordinatesEqual.trans⟩

abbrev Arrow (X Y : TelescopeContext) := Quotient (arrowSetoid X Y)

def classOf (f : Hom X Y) : Arrow X Y := Quotient.mk _ f

theorem class_eq_iff {f g : Hom X Y} : classOf f = classOf g ↔ CoordinatesEqual f g :=
  ⟨fun same => Quotient.exact (s := arrowSetoid X Y) same, fun same => Quotient.sound (s := arrowSetoid X Y) same⟩

def comp (first : Arrow X Y) (next : Arrow Y Z) : Arrow X Z :=
  Quotient.liftOn₂ first next (fun f g => classOf (thenDo f g)) fun _ _ _ _ firstEq nextEq =>
    class_eq_iff.mpr (firstEq.comp nextEq)

/-- Parallel typed substitutions modulo the equality of their coordinates
    in the dependent lookup types. -/
abbrev category : SortCategory where
  Obj := TelescopeContext
  Hom := Arrow
  id X := classOf (identity X)
  thenDo := comp
  id_then arrow := Quotient.inductionOn arrow fun f => congrArg classOf (contexts.id_then f)
  then_id arrow := Quotient.inductionOn arrow fun f => congrArg classOf (contexts.then_id f)
  assoc first next last := Quotient.inductionOn₃ first next last fun f g h => congrArg classOf (contexts.assoc f g h)

def intoQuotient : Functor contexts category where
  obj := id
  map := classOf
  map_id _ := rfl
  map_comp _ _ := rfl

end Judgmental
end SyntacticCwF.HoTTComprehension
