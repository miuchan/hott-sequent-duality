import SyntacticCwFHoTTTelescopeInduction

namespace SyntacticCwF.HoTTComprehension.TelescopeEndpoints

open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.OperationalHypercovers (Pullback)

variable {base X : TelescopeContext} (tower : Telescope comprehension base X)

/-- Keep the complete left endpoint, then read each declaration of the
    right endpoint in its reindexed prefix. This is the actual chosen
    written endpoint pullback over the original base. -/
def ordered : Pullback (D := contexts) tower.projection tower.projection :=
  (tower.reindex tower.projection).pullback

abbrev Total := (ordered tower).apex

def rightDeclarations : Telescope comprehension X (Total tower) :=
  (tower.reindex tower.projection).telescope

theorem rightDeclarations_projection : (rightDeclarations tower).projection = (ordered tower).left :=
  (tower.reindex tower.projection).projection_eq

/-- Two arrows into the ordered endpoint context are equal when their
    entire typed left and right endpoint substitutions agree. -/
theorem ext {Z : TelescopeContext} {first next : Hom Z (Total tower)}
    (left : thenDo first (ordered tower).left = thenDo next (ordered tower).left)
    (right : thenDo first (ordered tower).right = thenDo next (ordered tower).right) :
    first = next := by
  let P := ordered tower
  let s := thenDo next P.left
  let t := thenDo next P.right
  have fits : thenDo s tower.projection = thenDo t tower.projection :=
    (contexts.assoc _ _ _).trans ((congrArg (thenDo next) P.square).trans (contexts.assoc _ _ _).symm)
  exact (P.unique s t fits first left right).trans (P.unique s t fits next rfl rfl).symm

def pair {Z : TelescopeContext} (left right : Hom Z X)
    (obeys : thenDo left tower.projection = thenDo right tower.projection) :
    Hom Z (Total tower) :=
  (ordered tower).lift left right obeys

theorem pair_left {Z : TelescopeContext} (left right : Hom Z X)
    (obeys : thenDo left tower.projection = thenDo right tower.projection) :
    thenDo (pair tower left right obeys) (ordered tower).left = left :=
  (ordered tower).lift_left left right obeys

theorem pair_right {Z : TelescopeContext} (left right : Hom Z X)
    (obeys : thenDo left tower.projection = thenDo right tower.projection) :
    thenDo (pair tower left right obeys) (ordered tower).right = right :=
  (ordered tower).lift_right left right obeys

/-- Substitution into the literal endpoint pairing keeps both whole
    tuples, and the equality is strict in the written context category. -/
theorem pair_substitute {Y Z : TelescopeContext} (left right : Hom Z X)
    (obeys : thenDo left tower.projection = thenDo right tower.projection)
    (change : Hom Y Z) :
    thenDo change (pair tower left right obeys) =
      pair tower (thenDo change left) (thenDo change right)
        ((contexts.assoc _ _ _).trans ((congrArg (thenDo change) obeys).trans (contexts.assoc _ _ _).symm)) := by
  apply ext tower
  · exact (contexts.assoc _ _ _).trans ((congrArg (thenDo change) (pair_left tower left right obeys)).trans
      (pair_left tower _ _ _).symm)
  · exact (contexts.assoc _ _ _).trans ((congrArg (thenDo change) (pair_right tower left right obeys)).trans
      (pair_right tower _ _ _).symm)

abbrev chosenPath := (telescopeInduction base tower).path

/-- Name the entire pair of original contextual path endpoints in the
    actual ordered display; their common base is determined by induction. -/
def endpointMap : Hom (chosenPath tower).total (Total tower) :=
  pair tower (chosenPath tower).source (chosenPath tower).target (telescopeInduction_over base tower)

theorem endpointMap_left : thenDo (endpointMap tower) (ordered tower).left = (chosenPath tower).source :=
  pair_left tower _ _ _

theorem endpointMap_right : thenDo (endpointMap tower) (ordered tower).right = (chosenPath tower).target :=
  pair_right tower _ _ _

def diagonal : Hom X (Total tower) := pair tower (identity X) (identity X) rfl

theorem reflexivity_endpointMap : thenDo (chosenPath tower).refl (endpointMap tower) = diagonal tower := by
  apply ext tower
  · exact (contexts.assoc _ _ _).trans
      ((congrArg (thenDo (chosenPath tower).refl) (endpointMap_left tower)).trans
        ((chosenPath tower).refl_source.trans (pair_left tower _ _ _).symm))
  · exact (contexts.assoc _ _ _).trans
      ((congrArg (thenDo (chosenPath tower).refl) (endpointMap_right tower)).trans
        ((chosenPath tower).refl_target.trans (pair_right tower _ _ _).symm))

/-- Over the empty context every pair is compatible. Thus the same
    ordered pullback is the actual binary context square. -/
def product (tower : Telescope comprehension emptyContext X) : ContextSquare contexts X where
  total := Total tower
  first := (ordered tower).left
  second := (ordered tower).right
  pair a b := pair tower a b ((forget_unique (thenDo a tower.projection)).trans
    (forget_unique (thenDo b tower.projection)).symm)
  pair_first _ _ := pair_left tower _ _ _
  pair_second _ _ := pair_right tower _ _ _
  ext := ext tower

/-- The actual endpoint product for a formed context uses its own
    written declaration telescope over the empty context. -/
abbrev contextProduct (X : TelescopeContext) := product (declarations X.written X.formed)

end SyntacticCwF.HoTTComprehension.TelescopeEndpoints
