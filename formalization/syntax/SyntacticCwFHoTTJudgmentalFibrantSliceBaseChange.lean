import SyntacticCwFHoTTJudgmentalFibrantSlice

namespace SyntacticCwF.HoTTComprehension.Judgmental.FibrantSlice.BaseChange

open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.OperationalHypercovers (Pullback)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Functor Inverse)

local infixr:70 " ≫ " => Judgmental.comp

variable {B S : TelescopeContext} (u : Judgmental.Arrow S B)

private theorem pullback_ext {A C T : TelescopeContext} {a : Judgmental.Arrow A T} {b : Judgmental.Arrow C T}
    (p : Pullback (D := Judgmental.category) a b) {R : TelescopeContext} {first next : Judgmental.Arrow R p.apex}
    (left : first ≫ p.left = next ≫ p.left) (right : first ≫ p.right = next ≫ p.right) :
    first = next := by
  have agrees : (next ≫ p.left) ≫ a = (next ≫ p.right) ≫ b :=
    (Judgmental.category.assoc next p.left a).trans
      ((congrArg (Judgmental.comp next) p.square).trans (Judgmental.category.assoc next p.right b).symm)
  exact (p.unique _ _ agrees first left right).trans (p.unique _ _ agrees next rfl rfl).symm

/-- The actual displayed pullback of the original projection. -/
noncomputable def selected (X : Object B) : DisplayedPullback u X.projection :=
  chosenDisplayedPullback u (Classical.choice X.displayed)

/-- The reindexed fibrant object uses the original left pullback leg
    as its projection over the new base. -/
noncomputable def object (X : Object B) : Object S :=
  ⟨(selected u X).square.apex, (selected u X).square.left, ⟨(selected u X).display⟩⟩

variable {X Y Z : Object B}

private theorem map_agrees (f : Arrow X Y) :
    (selected u X).square.left ≫ u = ((selected u X).square.right ≫ f.value) ≫ Y.projection :=
  (selected u X).square.square.trans
    ((congrArg (Judgmental.comp (selected u X).square.right) f.over.symm).trans
      (Judgmental.category.assoc (selected u X).square.right f.value Y.projection).symm)

/-- Reindex the original slice map by the universal property of the
    selected target pullback. -/
noncomputable def map (f : Arrow X Y) : Arrow (object u X) (object u Y) :=
  let left := (selected u X).square.left
  let right := (selected u X).square.right ≫ f.value
  let target := (selected u Y).square
  ⟨target.lift left right (map_agrees u f), target.lift_left left right (map_agrees u f)⟩

theorem map_left (f : Arrow X Y) :
    (map u f).value ≫ (selected u Y).square.left = (selected u X).square.left :=
  (map u f).over

theorem map_right (f : Arrow X Y) :
    (map u f).value ≫ (selected u Y).square.right = (selected u X).square.right ≫ f.value :=
  (selected u Y).square.lift_right _ _ (map_agrees u f)

private theorem map_id (X : Object B) : map u (Arrow.identity X) = Arrow.identity (object u X) := by
  apply Arrow.ext
  apply pullback_ext (selected u X).square
  · exact (map_left u (Arrow.identity X)).trans (Judgmental.category.id_then _).symm
  · exact (map_right u (Arrow.identity X)).trans
      ((Judgmental.category.then_id _).trans (Judgmental.category.id_then _).symm)

private theorem map_comp (f : Arrow X Y) (g : Arrow Y Z) :
    map u (f.thenMap g) = (map u f).thenMap (map u g) := by
  apply Arrow.ext
  let left := (selected u Z).square.left
  let right := (selected u Z).square.right
  let one := (map u f).value
  let two := (map u g).value
  apply pullback_ext (selected u Z).square
  · exact (map_left u (f.thenMap g)).trans
      (((Judgmental.category.assoc one two left).trans
        ((congrArg (Judgmental.comp one) (map_left u g)).trans (map_left u f))).symm)
  · exact (map_right u (f.thenMap g)).trans
      (((Judgmental.category.assoc one two right).trans
        ((congrArg (Judgmental.comp one) (map_right u g)).trans
          ((Judgmental.category.assoc one (selected u Y).square.right g.value).symm.trans
            ((congrArg (fun t => t ≫ g.value) (map_right u f)).trans
              (Judgmental.category.assoc (selected u X).square.right f.value g.value))))).symm)

/-- Pullback along any judgmental quotient substitution gives an
    ordinary functor between the two actual fibrant slices. -/
noncomputable def functor : Functor (category B) (category S) where
  obj := object u
  map := map u
  map_id := map_id u
  map_comp := map_comp u

private theorem square_agrees (f : Arrow X Y) {P : TelescopeContext}
    (a : Judgmental.Arrow P (object u Y).total) (b : Judgmental.Arrow P X.total)
    (fits : a ≫ (selected u Y).square.right = b ≫ f.value) :
    (a ≫ (selected u Y).square.left) ≫ u = b ≫ X.projection := by
  calc
    _ = a ≫ (selected u Y).square.left ≫ u := Judgmental.category.assoc a (selected u Y).square.left u
    _ = a ≫ (selected u Y).square.right ≫ Y.projection :=
      congrArg (Judgmental.comp a) (selected u Y).square.square
    _ = (a ≫ (selected u Y).square.right) ≫ Y.projection :=
      (Judgmental.category.assoc a (selected u Y).square.right Y.projection).symm
    _ = (b ≫ f.value) ≫ Y.projection := congrArg (fun g => g ≫ Y.projection) fits
    _ = b ≫ f.value ≫ Y.projection := Judgmental.category.assoc b f.value Y.projection
    _ = _ := congrArg (Judgmental.comp b) f.over

/-- The reindexed arrow and the old source projection form the
    actual pullback of the original arrow along the old target leg.
    This second universal property uses the same selected objects. -/
noncomputable def square (f : Arrow X Y) :
    Pullback (D := Judgmental.category) (selected u Y).square.right f.value := by
  let source := (selected u X).square
  let target := (selected u Y).square
  let lifted {P : TelescopeContext} (a : Judgmental.Arrow P target.apex) (b : Judgmental.Arrow P X.total)
      (fits : a ≫ target.right = b ≫ f.value) :=
    source.lift (a ≫ target.left) b (square_agrees u f a b fits)
  have readsLeft {P : TelescopeContext} (a : Judgmental.Arrow P target.apex) (b : Judgmental.Arrow P X.total)
      (fits : a ≫ target.right = b ≫ f.value) :
      lifted a b fits ≫ source.left = a ≫ target.left :=
    source.lift_left _ _ _
  have readsRight {P : TelescopeContext} (a : Judgmental.Arrow P target.apex) (b : Judgmental.Arrow P X.total)
      (fits : a ≫ target.right = b ≫ f.value) :
      lifted a b fits ≫ source.right = b :=
    source.lift_right _ _ _
  exact
    { apex := source.apex
      left := (map u f).value
      right := source.right
      square := map_right u f
      lift := lifted
      lift_left := fun a b fits => by
        apply pullback_ext target
        · calc
            _ = lifted a b fits ≫ (map u f).value ≫ target.left :=
              Judgmental.category.assoc (lifted a b fits) (map u f).value target.left
            _ = lifted a b fits ≫ source.left := congrArg (Judgmental.comp (lifted a b fits)) (map_left u f)
            _ = _ := readsLeft a b fits
        · calc
            _ = lifted a b fits ≫ (map u f).value ≫ target.right :=
              Judgmental.category.assoc (lifted a b fits) (map u f).value target.right
            _ = lifted a b fits ≫ source.right ≫ f.value :=
              congrArg (Judgmental.comp (lifted a b fits)) (map_right u f)
            _ = (lifted a b fits ≫ source.right) ≫ f.value :=
              (Judgmental.category.assoc (lifted a b fits) source.right f.value).symm
            _ = b ≫ f.value := congrArg (fun g => g ≫ f.value) (readsRight a b fits)
            _ = _ := fits.symm
      lift_right := readsRight
      unique := fun a b fits candidate readLeft readRight => by
        have baseRead : candidate ≫ source.left = a ≫ target.left := by
          calc
            _ = candidate ≫ (map u f).value ≫ target.left :=
              congrArg (Judgmental.comp candidate) (map_left u f).symm
            _ = (candidate ≫ (map u f).value) ≫ target.left :=
              (Judgmental.category.assoc candidate (map u f).value target.left).symm
            _ = _ := congrArg (fun g => g ≫ target.left) readLeft
        exact source.unique (a ≫ target.left) b (square_agrees u f a b fits) candidate baseRead readRight }

/-- A displayed arrow reindexes to a displayed arrow by the actual
    second pullback square and its two-leg comparison. -/
theorem preservesDisplay (f : Arrow X Y) (display : Display f) : Display (map u f) := by
  obtain ⟨original⟩ := display
  let actual := square u f
  let chosen := original.pullback (selected u Y).square.right
  let compared := comparePullbacks actual chosen.square
  have read : compared.forward ≫ chosen.square.left = (map u f).value := compared.readsLeft
  exact ⟨read ▸ chosen.display.precomposeIso compared.inverse⟩

/-- A weak displayed arrow reindexes weakly at the actual new base. -/
theorem preservesDisplayedWeak (f : Arrow X Y) (display : Display f) (weak : Weak f) :
    Weak (map u f) :=
  actualBrownAxioms.acyclicBaseChange (Classical.choice display) weak
    (selected u Y).square.right (square u f)

theorem preservesMarked (f : Arrow X Y) (marked : Marked f) : Marked (map u f) :=
  ⟨preservesDisplay u f marked.1, preservesDisplayedWeak u f marked.1 marked.2⟩


private theorem composedDisplay {P Q R : Object B} {a : Arrow P Q} {b : Arrow Q R}
    (first : Display a) (next : Display b) : Display (a.thenMap b) := by
  obtain ⟨one⟩ := first
  obtain ⟨two⟩ := next
  exact ⟨one.compose two⟩

private theorem product_rightDisplay (X Y : Object B) :
    Display (pullback (toTerminal X) (toTerminal Y) (toTerminal_display Y)).right := by
  let product := pullback (toTerminal X) (toTerminal Y) (toTerminal_display Y)
  let flipped := pullback (toTerminal Y) (toTerminal X) (toTerminal_display X)
  let compared := comparePullbacks (swapPullback product) flipped
  obtain ⟨original⟩ := pullback_left_display (toTerminal Y) (toTerminal X) (toTerminal_display X)
  have reads : compared.forward.value ≫ flipped.left.value = product.right.value :=
    congrArg Arrow.value compared.readsLeft
  exact ⟨reads ▸ original.precomposeIso (forgetInverse compared.inverse)⟩

/-- Over the fixed base, factor the graph of a weak map into the
    product with its domain. Both projections from this factor are
    then acyclic displays in the slice. This yields preservation of
    all weak maps from preservation of acyclic displays. -/
theorem preservesWeak (f : Arrow X Y) (weak : Weak f) : Weak (map u f) := by
  let product := pullback (toTerminal X) (toTerminal Y) (toTerminal_display Y)
  have agrees : Arrow.thenMap (Arrow.identity X) (toTerminal X) = f.thenMap (toTerminal Y) :=
    (toTerminal_unique _).trans (toTerminal_unique _).symm
  let graph := product.lift (Arrow.identity X) f agrees
  let staged := factor graph
  let i := staged.incoming
  let left := staged.endpoint.thenMap product.left
  let right := staged.endpoint.thenMap product.right
  have leftDisplay : Display left := composedDisplay staged.display
    (pullback_left_display (toTerminal X) (toTerminal Y) (toTerminal_display Y))
  have rightDisplay : Display right := composedDisplay staged.display (product_rightDisplay X Y)
  have first : i.thenMap left = Arrow.identity X := by
    have associate : i.thenMap left = (i.thenMap staged.endpoint).thenMap product.left :=
      ((category B).assoc i staged.endpoint product.left).symm
    have read : (i.thenMap staged.endpoint).thenMap product.left = graph.thenMap product.left :=
      congrArg (fun arrow : Arrow X product.apex => arrow.thenMap product.left) staged.factors
    exact associate.trans (read.trans (product.lift_left (Arrow.identity X) f agrees))
  have next : i.thenMap right = f := by
    have associate : i.thenMap right = (i.thenMap staged.endpoint).thenMap product.right :=
      ((category B).assoc i staged.endpoint product.right).symm
    have read : (i.thenMap staged.endpoint).thenMap product.right = graph.thenMap product.right :=
      congrArg (fun arrow : Arrow X product.apex => arrow.thenMap product.right) staged.factors
    exact associate.trans (read.trans (product.lift_right (Arrow.identity X) f agrees))
  have leftTotal : Weak (i.thenMap left) := first.symm ▸ (marked_identity X).2
  have rightTotal : Weak (i.thenMap right) := next.symm ▸ weak
  have leftWeak : Weak left := (weak_two_of_three i.value left.value).2.1 staged.weak leftTotal
  have rightWeak : Weak right := (weak_two_of_three i.value right.value).2.1 staged.weak rightTotal
  have changedLeft : Weak (map u left) := preservesDisplayedWeak u left leftDisplay leftWeak
  have changedRight : Weak (map u right) := preservesDisplayedWeak u right rightDisplay rightWeak
  let newI := map u i
  let newLeft := map u left
  let newRight := map u right
  have leftRead : newI.thenMap newLeft = Arrow.identity (object u X) :=
    (map_comp u i left).symm.trans ((congrArg (map u) first).trans (map_id u X))
  have rightRead : newI.thenMap newRight = map u f :=
    (map_comp u i right).symm.trans (congrArg (map u) next)
  have changedLeftTotal : Weak (newI.thenMap newLeft) := leftRead.symm ▸ (marked_identity _).2
  have changedIncoming : Weak newI := (weak_two_of_three newI.value newLeft.value).2.2 changedLeft changedLeftTotal
  have changedTotal : Weak (newI.thenMap newRight) := (weak_two_of_three newI.value newRight.value).1 changedIncoming changedRight
  exact rightRead ▸ changedTotal

end SyntacticCwF.HoTTComprehension.Judgmental.FibrantSlice.BaseChange
