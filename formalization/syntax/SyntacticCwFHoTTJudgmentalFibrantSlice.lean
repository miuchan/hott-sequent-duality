import SyntacticCwFHoTTJudgmentalBrownAxioms

namespace SyntacticCwF.HoTTComprehension.Judgmental.FibrantSlice

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.OperationalHypercovers (Pullback HypercoverSystem)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Functor Inverse)

variable {B : TelescopeContext}

local infixr:70 " ≫ₐ " => Judgmental.comp

/-- The fibrant objects in the slice are the actual quotient arrows
    to the base admitting a displayed presentation. Presentations are
    retained propositionally, so they do not distinguish objects. -/
structure Object (B : TelescopeContext) where
  total : TelescopeContext
  projection : Judgmental.Arrow total B
  displayed : Nonempty (PresentedDisplay projection)

/-- Slice arrows are actual quotient substitutions over the fixed base. -/
structure Arrow (source target : Object B) where
  value : Judgmental.Arrow source.total target.total
  over : value ≫ₐ target.projection = source.projection

namespace Arrow

variable {X Y Z : Object B}

/-- A slice arrow is determined by its original quotient substitution. -/
theorem ext {first next : Arrow X Y} (same : first.value = next.value) : first = next := by
  cases first
  cases next
  cases same
  rfl

def identity (X : Object B) : Arrow X X :=
  ⟨Judgmental.category.id X.total, Judgmental.category.id_then X.projection⟩

def thenMap (first : Arrow X Y) (next : Arrow Y Z) : Arrow X Z :=
  ⟨first.value ≫ₐ next.value,
    (Judgmental.category.assoc first.value next.value Z.projection).trans
      ((congrArg (Judgmental.comp first.value) next.over).trans first.over)⟩

end Arrow

/-- The ordinary fibrant slice of the judgmental substitution category. -/
def category (B : TelescopeContext) : SortCategory where
  Obj := Object B
  Hom := Arrow
  id := Arrow.identity
  thenDo := Arrow.thenMap
  id_then f := Arrow.ext (Judgmental.category.id_then f.value)
  then_id f := Arrow.ext (Judgmental.category.then_id f.value)
  assoc f g h := Arrow.ext (Judgmental.category.assoc f.value g.value h.value)

/-- Forget only the object projections and the over-base equations. -/
def forget (B : TelescopeContext) : Functor (category B) Judgmental.category where
  obj X := X.total
  map arrow := arrow.value
  map_id _ := rfl
  map_comp _ _ := rfl

variable {X Y Z : Object B}

/-- The fibrations of the slice are the actual presented displays. -/
def Display (arrow : Arrow X Y) : Prop := Nonempty (PresentedDisplay arrow.value)

/-- Weak equivalences are those of the original judgmental category. -/
abbrev Weak (arrow : Arrow X Y) : Prop := Judgmental.Weak arrow.value

/-- Hypercovers in this slice are its acyclic displayed substitutions. -/
abbrev Marked (arrow : Arrow X Y) : Prop := Display arrow ∧ Weak arrow

/-- The terminal object of the slice is the original identity on the
    fixed base, presented by its empty telescope. -/
def terminal (B : TelescopeContext) : Object B :=
  ⟨B, Judgmental.category.id B, ⟨isoDisplay _ ⟨Judgmental.category.id B,
    Judgmental.category.id_then _, Judgmental.category.id_then _⟩⟩⟩

def toTerminal (X : Object B) : Arrow X (terminal B) :=
  ⟨X.projection, Judgmental.category.then_id X.projection⟩

theorem toTerminal_unique (f : Arrow X (terminal B)) : f = toTerminal X :=
  Arrow.ext ((Judgmental.category.then_id f.value).symm.trans f.over)

theorem toTerminal_display (X : Object B) : Display (toTerminal X) :=
  X.displayed

section Pullbacks

variable (first : Arrow X Z) (next : Arrow Y Z)

/-- The apex of an actual displayed pullback lies in the fibrant slice,
    with its base projection given by the original left leg. -/
noncomputable def pullbackObject (ambient : Pullback (D := Judgmental.category) first.value next.value)
    (leftDisplay : DisplayedPullback first.value next.value) (same : leftDisplay.square = ambient) : Object B :=
  ⟨ambient.apex, ambient.left ≫ₐ X.projection,
    ⟨(same ▸ leftDisplay.display).compose (Classical.choice X.displayed)⟩⟩

/-- The selected original pullback over the target total context. -/
noncomputable def ambientPullback (display : Display next) : DisplayedPullback first.value next.value :=
  chosenDisplayedPullback first.value (Classical.choice display)

/-- The original pullback carries the unique commuting slices maps.
    Its apex and both underlying legs are the selected ambient ones. -/
noncomputable def pullback (display : Display next) : Pullback (D := category B) first next := by
  let selected := ambientPullback first next display
  let ambient := selected.square
  let model := pullbackObject first next ambient selected rfl
  let left : Arrow model X := ⟨ambient.left, rfl⟩
  have exactProjection : ambient.right ≫ₐ Y.projection = model.projection := by
    calc
      _ = ambient.right ≫ₐ next.value ≫ₐ Z.projection := congrArg (Judgmental.comp ambient.right) next.over.symm
      _ = (ambient.right ≫ₐ next.value) ≫ₐ Z.projection :=
        (Judgmental.category.assoc ambient.right next.value Z.projection).symm
      _ = (ambient.left ≫ₐ first.value) ≫ₐ Z.projection :=
        congrArg (fun f => f ≫ₐ Z.projection) ambient.square.symm
      _ = ambient.left ≫ₐ first.value ≫ₐ Z.projection := Judgmental.category.assoc ambient.left first.value Z.projection
      _ = _ := congrArg (Judgmental.comp ambient.left) first.over
  let right : Arrow model Y := ⟨ambient.right, exactProjection⟩
  let lifted {P : Object B} (a : Arrow P X) (b : Arrow P Y) (agrees : Arrow.thenMap a first = Arrow.thenMap b next) :
      Arrow P model := by
    let same : a.value ≫ₐ first.value = b.value ≫ₐ next.value := congrArg Arrow.value agrees
    let found := ambient.lift a.value b.value same
    have over : found ≫ₐ model.projection = P.projection :=
      (Judgmental.category.assoc found ambient.left X.projection).symm.trans
        ((congrArg (fun f => f ≫ₐ X.projection) (ambient.lift_left a.value b.value same)).trans a.over)
    exact ⟨found, over⟩
  exact
    { apex := model
      left := left
      right := right
      square := Arrow.ext ambient.square
      lift := lifted
      lift_left := fun a b agrees => Arrow.ext (ambient.lift_left a.value b.value (congrArg Arrow.value agrees))
      lift_right := fun a b agrees => Arrow.ext (ambient.lift_right a.value b.value (congrArg Arrow.value agrees))
      unique := fun a b agrees candidate leftRead rightRead =>
        Arrow.ext (ambient.unique a.value b.value (congrArg Arrow.value agrees) candidate.value
          (congrArg Arrow.value leftRead) (congrArg Arrow.value rightRead)) }

theorem pullback_left_display (display : Display next) : Display (pullback first next display).left :=
  ⟨(ambientPullback first next display).display⟩

theorem pullback_left_weak (display : Display next) (weak : Weak next) :
    Weak (pullback first next display).left :=
  actualBrownAxioms.acyclicBaseChange (Classical.choice display) weak first.value
    (ambientPullback first next display).square

end Pullbacks

/-- A concrete weak/display factorization in the fibrant slice. -/
structure Factorization (f : Arrow X Y) where
  middle : Object B
  incoming : Arrow X middle
  endpoint : Arrow middle Y
  weak : Weak incoming
  display : Display endpoint
  factors : Arrow.thenMap incoming endpoint = f

/-- The source-oriented mapping path already constructed for the
    original substitution gives the actual weak/display factorization
    over the base, with both quotient arrows unchanged. -/
noncomputable def factor (f : Arrow X Y) : Factorization f := by
  let M := sourceMappingPath f.value
  let original := M.factor
  let middle : Object B :=
    ⟨original.total, original.endpoint ≫ₐ Y.projection,
      ⟨original.display.compose (Classical.choice Y.displayed)⟩⟩
  let upper : Arrow X middle :=
    ⟨original.incoming, (Judgmental.category.assoc original.incoming original.endpoint Y.projection).symm.trans
      ((congrArg (fun u => u ≫ₐ Y.projection) original.factors).trans f.over)⟩
  let lower : Arrow middle Y := ⟨original.endpoint, rfl⟩
  exact ⟨middle, upper, lower, sourceMappingPath_incoming_weak f.value, ⟨original.display⟩, Arrow.ext original.factors⟩

/-- A strict isomorphism over the base is an isomorphism of the
    original contexts with its literal inverse substitution. -/
def forgetInverse {f : Arrow X Y} (inverse : Inverse (E := category B) f) :
    Inverse (E := Judgmental.category) f.value :=
  ⟨inverse.inv.value, congrArg Arrow.value inverse.forward_inv, congrArg Arrow.value inverse.inv_forward⟩

theorem marked_of_iso {f : Arrow X Y} (inverse : Inverse (E := category B) f) : Marked f :=
  ⟨⟨isoDisplay f.value (forgetInverse inverse)⟩,
    actualContextualPathObjects.weak_of_iso (forgetInverse inverse)⟩

theorem marked_identity (X : Object B) : Marked (Arrow.identity X) :=
  marked_of_iso ⟨Arrow.identity X, (category B).id_then _, (category B).id_then _⟩

theorem marked_composition {first : Arrow X Y} {next : Arrow Y Z} (a : Marked first) (b : Marked next) :
    Marked (first.thenMap next) := by
  obtain ⟨⟨firstDisplay⟩, firstWeak⟩ := a
  obtain ⟨⟨nextDisplay⟩, nextWeak⟩ := b
  exact ⟨⟨firstDisplay.compose nextDisplay⟩, (weak_two_of_three first.value next.value).1 firstWeak nextWeak⟩

/-- The ordinary cocycle theory applies to the actual acyclic displays
    in the fibrant slice, with chosen base changes inside that slice. -/
noncomputable def hypercovers (B : TelescopeContext) : HypercoverSystem (D := category B) (fun {_ _} f => Marked f) where
  identities := marked_identity
  composition := marked_composition
  isomorphisms := fun ⟨inverse⟩ => marked_of_iso inverse
  baseChange first next marked :=
    ⟨pullback first next marked.1, pullback_left_display first next marked.1, pullback_left_weak first next marked.1 marked.2⟩

end SyntacticCwF.HoTTComprehension.Judgmental.FibrantSlice
