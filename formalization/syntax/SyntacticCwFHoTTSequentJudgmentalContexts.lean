import SyntacticCwFHoTTSequentJudgmentalReflection
import SyntacticCwFHoTTSequentTupleCoordinates
import SyntacticCwFHoTTJudgmentalArrows

namespace SyntacticCwF.HoTTSequent.JudgmentalContexts

open HoTTJudgments (TypedSubstitution lookup_formed)
open HoTTRaw (Sub)
open HoTTComprehension (TelescopeContext Hom CoordinatesEqual)
open HoTTComprehension.Judgmental (Arrow classOf class_eq_iff)
open ConvertedQuotient (TermEquation ProofEquation writtenTerm writtenProof)
open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Functor)
open RawBinders (Expr)

/-- A category of written substitution trees is determined by the tree
    constructors and a derivable equation on every original coordinate. -/
structure TuplePresentation where
  Derives : (X Y : TelescopeContext) → Sub Y.size X.size → Type
  typed : ∀ {X Y map}, Derives X Y map → TypedSubstitution Y.written X.written map
  identity : (X : TelescopeContext) → Derives X X Expr.var
  compose : ∀ {X Y Z f g}, Derives X Y f → Derives Y Z g → Derives X Z (g.thenDo f)
  exists_tree : ∀ {X Y map}, TypedSubstitution Y.written X.written map → Nonempty (Derives X Y map)
  equation : ∀ {X Y f g}, Derives X Y f → Derives X Y g → Prop
  exact_coordinates : ∀ {X Y f g} (first : Derives X Y f) (next : Derives X Y g),
    equation first next ↔ CoordinatesEqual (⟨f, typed first⟩ : Hom X Y) ⟨g, typed next⟩

namespace TuplePresentation

variable (S : TuplePresentation) {X Y Z W : TelescopeContext}

abbrev Tuple (X Y : TelescopeContext) := (map : Sub Y.size X.size) × S.Derives X Y map

def checked (tree : S.Tuple X Y) : Hom X Y := ⟨tree.1, S.typed tree.2⟩

def tupleSetoid (X Y : TelescopeContext) : Setoid (S.Tuple X Y) where
  r first next := S.equation first.2 next.2
  iseqv := ⟨
    fun tree => (S.exact_coordinates tree.2 tree.2).mpr (CoordinatesEqual.refl (S.checked tree)),
    fun same => (S.exact_coordinates _ _).mpr ((S.exact_coordinates _ _).mp same).symm,
    fun first next => (S.exact_coordinates _ _).mpr
      (((S.exact_coordinates _ _).mp first).trans ((S.exact_coordinates _ _).mp next))⟩

abbrev Map (X Y : TelescopeContext) := Quotient (S.tupleSetoid X Y)

def tupleClass (tree : S.Tuple X Y) : S.Map X Y := Quotient.mk _ tree

def read : S.Map X Y → Arrow X Y :=
  Quotient.lift (fun tree => classOf (S.checked tree)) fun _ _ same =>
    class_eq_iff.mpr ((S.exact_coordinates _ _).mp same)

theorem read_injective : Function.Injective (@read S X Y) := by
  intro f g
  refine Quotient.inductionOn₂ f g ?_
  intro first next same
  exact Quotient.sound ((S.exact_coordinates first.2 next.2).mpr (class_eq_iff.mp same))

theorem read_surjective : Function.Surjective (@read S X Y) := by
  intro arrow
  refine Quotient.inductionOn arrow ?_
  intro map
  obtain ⟨tree⟩ := S.exists_tree map.property
  exact ⟨S.tupleClass ⟨map.val, tree⟩, rfl⟩

def composeMap (first : S.Map X Y) (next : S.Map Y Z) : S.Map X Z :=
  Quotient.liftOn₂ first next (fun f g => S.tupleClass ⟨g.1.thenDo f.1, S.compose f.2 g.2⟩)
    (fun _ _ _ _ firstEq nextEq => Quotient.sound ((S.exact_coordinates _ _).mpr
      (((S.exact_coordinates _ _).mp firstEq).comp ((S.exact_coordinates _ _).mp nextEq))))

theorem read_compose (first : S.Map X Y) (next : S.Map Y Z) :
    S.read (S.composeMap first next) = HoTTComprehension.Judgmental.comp (S.read first) (S.read next) :=
  Quotient.inductionOn₂ first next (fun _ _ => rfl)

def category : SortCategory where
  Obj := TelescopeContext
  Hom := S.Map
  id X := S.tupleClass ⟨Expr.var, S.identity X⟩
  thenDo := S.composeMap
  id_then f := S.read_injective ((S.read_compose _ _).trans (HoTTComprehension.Judgmental.category.id_then (S.read f)))
  then_id f := S.read_injective ((S.read_compose _ _).trans (HoTTComprehension.Judgmental.category.then_id (S.read f)))
  assoc f g h := S.read_injective (by
    simp only [S.read_compose]
    exact HoTTComprehension.Judgmental.category.assoc (S.read f) (S.read g) (S.read h))

def readFunctor : Functor S.category HoTTComprehension.Judgmental.category where
  obj := id
  map := S.read
  map_id _ := rfl
  map_comp := S.read_compose

theorem read_id (X : TelescopeContext) :
    S.read (S.category.id X) = HoTTComprehension.Judgmental.category.id X := rfl

noncomputable def write (f : Arrow X Y) : S.Map X Y := Classical.choose (S.read_surjective f)

theorem read_write (f : Arrow X Y) : S.read (S.write f) = f :=
  Classical.choose_spec (S.read_surjective f)

theorem write_read (f : S.Map X Y) : S.write (S.read f) = f :=
  S.read_injective (S.read_write (S.read f))

variable (T : TuplePresentation)

def translateMap (translate : ∀ {X Y map}, S.Derives X Y map → T.Derives X Y map) : S.Map X Y → T.Map X Y :=
  Quotient.lift (fun tree => T.tupleClass ⟨tree.1, translate tree.2⟩) fun _ _ same =>
    Quotient.sound ((T.exact_coordinates _ _).mpr ((S.exact_coordinates _ _).mp same))

theorem translateMap_reads (translate : ∀ {X Y map}, S.Derives X Y map → T.Derives X Y map) (f : S.Map X Y) :
    T.read (S.translateMap T translate f) = S.read f :=
  Quotient.inductionOn f (fun _ => rfl)

def translateFunctor (translate : ∀ {X Y map}, S.Derives X Y map → T.Derives X Y map) : Functor S.category T.category where
  obj := id
  map := S.translateMap T translate
  map_id _ := T.read_injective rfl
  map_comp f g := T.read_injective (calc
    _ = S.read (S.composeMap f g) := S.translateMap_reads T translate _
    _ = HoTTComprehension.Judgmental.comp (S.read f) (S.read g) := S.read_compose f g
    _ = HoTTComprehension.Judgmental.comp (T.read (S.translateMap T translate f))
        (T.read (S.translateMap T translate g)) := by
      rw [S.translateMap_reads T translate f, S.translateMap_reads T translate g]
    _ = _ := (T.read_compose _ _).symm)

end TuplePresentation

/-- Lexical tuples use equations of their actual written coordinate trees. -/
def termPresentation : TuplePresentation where
  Derives X Y := TermTuple Y.written X.written
  typed := TermTuple.typed
  identity X := .identity X.formed
  compose first next := .compose next first
  exists_tree := termTuple_exists
  equation first next := ∀ i, TermEquation (writtenTerm (first.coordinate i)) (writtenTerm (next.coordinate i))
  exact_coordinates := by
    intro X Y f g first next
    constructor
    · intro same i
      exact (same i).checked
    · intro same i
      exact TermEquation.ofChecked (same.typeEquality ⟨Y.written.lookup i, lookup_formed Y.formed i⟩) (same i)

/-- Sequent tuples use equations of their independently read coordinates. -/
def sequentPresentation : TuplePresentation where
  Derives X Y := SubstitutionProof Y.written X.written
  typed := SubstitutionProof.read
  identity X := .identity X.formed
  compose first next := .compose next first
  exists_tree checked := by
    obtain ⟨tree⟩ := termTuple_exists checked
    exact ⟨tree.compile⟩
  equation first next := ∀ i, ProofEquation (writtenProof (first.coordinate i)) (writtenProof (next.coordinate i))
  exact_coordinates := by
    intro X Y f g first next
    constructor
    · intro same i
      exact (same i).checked
    · intro same i
      exact ProofEquation.ofChecked (same.typeEquality ⟨Y.written.lookup i, lookup_formed Y.formed i⟩) (same i)

def compile : Functor termPresentation.category sequentPresentation.category :=
  termPresentation.translateFunctor sequentPresentation TermTuple.compile

def reverse : Functor sequentPresentation.category termPresentation.category :=
  sequentPresentation.translateFunctor termPresentation SubstitutionProof.toTermTuple

private def identityFunctor (C : SortCategory) : Functor C C where
  obj := id
  map := id
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The two translations are strict inverse functors. In particular they
    keep the original telescope, the dependent tuple and its composition. -/
theorem compile_reverse : compile.comp reverse = identityFunctor termPresentation.category := by
  refine Functor.ext_pointwise (first := compile.comp reverse) (next := identityFunctor termPresentation.category)
    (fun _ => rfl) ?_
  intro _ _ f
  apply heq_of_eq
  apply termPresentation.read_injective
  exact (sequentPresentation.translateMap_reads termPresentation SubstitutionProof.toTermTuple _).trans
    (termPresentation.translateMap_reads sequentPresentation TermTuple.compile f)

theorem reverse_compile : reverse.comp compile = identityFunctor sequentPresentation.category := by
  refine Functor.ext_pointwise (first := reverse.comp compile) (next := identityFunctor sequentPresentation.category)
    (fun _ => rfl) ?_
  intro _ _ f
  apply heq_of_eq
  apply sequentPresentation.read_injective
  exact (termPresentation.translateMap_reads sequentPresentation TermTuple.compile _).trans
    (sequentPresentation.translateMap_reads termPresentation SubstitutionProof.toTermTuple f)

end SyntacticCwF.HoTTSequent.JudgmentalContexts
