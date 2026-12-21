import SyntacticCwFHoTTJudgmentalWrittenPathBaseChange

namespace SyntacticCwF.HoTTComprehension.Judgmental.Identities

open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.OperationalHypercovers (Pullback)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Inverse)
open FibrantSlice.BaseChange (object selected map map_right)
open WrittenPathBaseChange (memberLift endpointLift pathLift memberSquare endpointSquare pathSquare)

noncomputable section

local infixr:70 " ≫ " => Judgmental.comp
local infixr:70 " ≫ₛ " => FibrantSlice.Arrow.thenMap

variable {Γ Δ : TelescopeContext} (A : Family Γ) (u : Arrow Δ Γ)

private abbrev old := familyRepresentative A
private abbrev new := familyRepresentative (pullFamily A u)
private abbrev typed := Products.pulledDeclaration A u
private abbrev raw := representative u

private def relabel {S B E : TelescopeContext} {f f' : Arrow S B} {g : Arrow E B}
    (same : f = f') (p : Pullback (D := category) f g) : Pullback (D := category) f' g where
  apex := p.apex
  left := p.left
  right := p.right
  square := (congrArg (comp p.left) same).symm.trans p.square
  lift a b fits := p.lift a b ((congrArg (comp a) same).trans fits)
  lift_left a b fits := p.lift_left a b ((congrArg (comp a) same).trans fits)
  lift_right a b fits := p.lift_right a b ((congrArg (comp a) same).trans fits)
  unique a b fits := p.unique a b ((congrArg (comp a) same).trans fits)

private def memberPB : Pullback (D := category) u (writtenDisplay (old A)).projection :=
  relabel (classOf_representative u) (memberSquare (raw u) (typed A u))

private def endsPB : Pullback (D := category) u (endpointObject (old A)).projection :=
  relabel (classOf_representative u) (endpointSquare (raw u) (typed A u))

private def wholePB : Pullback (D := category) u (wholePathObject (old A)).projection :=
  relabel (classOf_representative u) (pathSquare (raw u) (typed A u))

private def compare {X : FibrantSlice.Object Γ}
    (P : Pullback (D := category) u X.projection) (shown : Nonempty (PresentedDisplay P.left)) :
    FibrantSlice.Arrow (object u X) (⟨P.apex, P.left, shown⟩ : FibrantSlice.Object Δ) :=
  let found := comparePullbacks (selected u X).square P
  ⟨found.forward, found.readsLeft⟩

private theorem compare_right {X : FibrantSlice.Object Γ}
    (P : Pullback (D := category) u X.projection) (shown : Nonempty (PresentedDisplay P.left)) :
    (compare u P shown).value ≫ P.right = (selected u X).square.right :=
  (comparePullbacks (selected u X).square P).readsRight

private def compareInverse {X : FibrantSlice.Object Γ}
    (P : Pullback (D := category) u X.projection) (shown : Nonempty (PresentedDisplay P.left)) :
    Inverse (E := FibrantSlice.category Δ) (compare u P shown) := by
  let found := comparePullbacks (selected u X).square P
  let back := (comparePullbacks P (selected u X).square).forward
  exact ⟨⟨back, (comparePullbacks P (selected u X).square).readsLeft⟩,
    FibrantSlice.Arrow.ext found.inverse.forward_inv, FibrantSlice.Arrow.ext found.inverse.inv_forward⟩

private theorem readExt {S B T R : TelescopeContext} {f : Arrow S T} {g : Arrow B T}
    (P : Pullback (D := category) f g) {a b : Arrow R P.apex}
    (sameLeft : a ≫ P.left = b ≫ P.left) (sameRight : a ≫ P.right = b ≫ P.right) : a = b := by
  have fits := (category.assoc b P.left f).trans
    ((congrArg (comp b) P.square).trans (category.assoc b P.right g).symm)
  exact (P.unique _ _ fits a sameLeft sameRight).trans (P.unique _ _ fits b rfl rfl).symm

private theorem compare_natural {X Y : FibrantSlice.Object Γ} (f : FibrantSlice.Arrow X Y)
    (P : Pullback (D := category) u X.projection) (Q : Pullback (D := category) u Y.projection)
    (p : Nonempty (PresentedDisplay P.left)) (q : Nonempty (PresentedDisplay Q.left))
    (g : FibrantSlice.Arrow (⟨P.apex,P.left,p⟩ : FibrantSlice.Object Δ) ⟨Q.apex,Q.left,q⟩)
    (reads : g.value ≫ Q.right = P.right ≫ f.value) :
    map u f ≫ₛ compare u Q q = compare u P p ≫ₛ g := by
  apply FibrantSlice.Arrow.ext
  have first := (map u f ≫ₛ compare u Q q).over
  have next := (compare u P p ≫ₛ g).over
  apply readExt Q (first.trans next.symm)
  let old := (map u f).value
  let r := (compare u Q q).value
  let l := (compare u P p).value
  have lhs : (old ≫ r) ≫ Q.right = (selected u X).square.right ≫ f.value :=
    (category.assoc old r Q.right).trans ((congrArg (comp old) (compare_right u Q q)).trans (map_right u f))
  have rhs : (l ≫ g.value) ≫ Q.right = (selected u X).square.right ≫ f.value :=
    (category.assoc l g.value Q.right).trans ((congrArg (comp l) reads).trans
      ((category.assoc l P.right f.value).symm.trans (congrArg (· ≫ f.value) (compare_right u P p))))
  exact lhs.trans rhs.symm

/-- The actual selected slice pullback of the written endpoint
    telescope, compared with the original moved endpoint telescope. -/
def reindexEndpointDisplay : FibrantSlice.Arrow (object u (endpointObject (old A))) (endpointObject (new A u)) :=
  compare u (endsPB A u) (endpointObject (new A u)).displayed

def reindexEndpointDisplayInverse : Inverse (E := FibrantSlice.category Δ) (reindexEndpointDisplay A u) :=
  compareInverse u (endsPB A u) (endpointObject (new A u)).displayed

/-- The same chosen pullback comparison for the whole written path
    display, including its original proof coordinate. -/
def reindexWholePathDisplay : FibrantSlice.Arrow (object u (wholePathObject (old A))) (wholePathObject (new A u)) :=
  compare u (wholePB A u) (wholePathObject (new A u)).displayed

def reindexWholePathDisplayInverse : Inverse (E := FibrantSlice.category Δ) (reindexWholePathDisplay A u) :=
  compareInverse u (wholePB A u) (wholePathObject (new A u)).displayed

private abbrev memberDisplay := compare u (memberPB A u) (writtenDisplay (new A u)).displayed

private theorem memberDisplay_exact : memberDisplay A u = reindexNamedDisplay A u := by
  apply FibrantSlice.Arrow.ext
  apply readExt (memberPB A u)
  · exact (memberDisplay A u).over.trans (reindexNamedDisplay A u).over.symm
  · have first := compare_right u (memberPB A u) (writtenDisplay (new A u)).displayed
    have last : (memberPB A u).right = comprehension.lift A u := Products.reindexing_class A u
    exact first.trans ((congrArg (comp (reindexNamedDisplay A u).value) last).trans (reindexNamedDisplay_right A u)).symm

/-- The two actual chosen pullback comparisons commute with the
    original written joint endpoint projection. -/
theorem reindexWholePathDisplay_ends :
    map u (writtenEnds (old A)) ≫ₛ reindexEndpointDisplay A u =
      reindexWholePathDisplay A u ≫ₛ writtenEnds (new A u) :=
  compare_natural u (writtenEnds (old A)) (wholePB A u) (endsPB A u) _ _ (writtenEnds (new A u))
    (congrArg classOf (WrittenPathBaseChange.pathLift_ends (raw u) (typed A u)).symm)

theorem reindexEndpointDisplay_left :
    map u (endpointLeft (old A)) ≫ₛ reindexNamedDisplay A u =
      reindexEndpointDisplay A u ≫ₛ endpointLeft (new A u) :=
  (congrArg (fun f => map u (endpointLeft (old A)) ≫ₛ f) (memberDisplay_exact A u)).symm.trans
    (compare_natural u (endpointLeft (old A)) (endsPB A u) (memberPB A u) _ _ (endpointLeft (new A u))
      (congrArg classOf (WrittenPathBaseChange.endpointLift_left (raw u) (typed A u)).symm))

theorem reindexEndpointDisplay_right :
    map u (endpointRight (old A)) ≫ₛ reindexNamedDisplay A u =
      reindexEndpointDisplay A u ≫ₛ endpointRight (new A u) :=
  (congrArg (fun f => map u (endpointRight (old A)) ≫ₛ f) (memberDisplay_exact A u)).symm.trans
    (compare_natural u (endpointRight (old A)) (endsPB A u) (memberPB A u) _ _ (endpointRight (new A u))
      (congrArg classOf (WrittenPathBaseChange.endpointLift_right (raw u) (typed A u)).symm))

/-- The actual written reflexivity substitution is preserved by the
    same chosen slice comparison and the same written carrier map. -/
theorem reindexWholePathDisplay_reflexivity :
    map u (writtenReflexivity (old A)) ≫ₛ reindexWholePathDisplay A u =
      reindexNamedDisplay A u ≫ₛ writtenReflexivity (new A u) :=
  (compare_natural u (writtenReflexivity (old A)) (memberPB A u) (wholePB A u) _ _ (writtenReflexivity (new A u))
    (WrittenPathBaseChange.pathLift_reflexivity (raw u) (typed A u))).trans
      (congrArg (fun f => f ≫ₛ writtenReflexivity (new A u)) (memberDisplay_exact A u))

/-- The selected endpoint pullback sends the original paired boundary
    to the pair of the two actual substituted written members. -/
theorem reindexEndpointDisplay_boundary (a b : Member A) :
    (FibrantSlice.terminalComparisonInverse u).inv ≫ₛ map u (writtenBoundary A a b) ≫ₛ reindexEndpointDisplay A u =
      writtenBoundary (pullFamily A u) (pullMember u a) (pullMember u b) := by
  let D := FibrantSlice.category Δ
  let start := (FibrantSlice.terminalComparisonInverse u).inv
  let w := writtenBoundary A a b
  let selected := reindexEndpointDisplay A u
  let B := pullFamily A u
  let a' := pullMember u a
  let b' := pullMember u b
  let moved := start ≫ₛ map u w ≫ₛ selected
  let found := writtenBoundary B a' b'
  let P := writtenEndpointProduct (new A u)
  have read {old : FibrantSlice.Arrow (endpointObject (old A)) (writtenDisplay (old A))}
      {new : FibrantSlice.Arrow (endpointObject (new A u)) (writtenDisplay (new A u))}
      (x : Member A) (fiber : map u old ≫ₛ reindexNamedDisplay A u = selected ≫ₛ new)
      (endpoint : w ≫ₛ old = writtenMember A x) :
      moved ≫ₛ new = writtenMember B (pullMember u x) := by
    let last := reindexNamedDisplay A u
    let rise := FibrantSlice.BaseChange.functor u
    exact (D.assoc start (map u w ≫ₛ selected) new).trans
      ((congrArg (D.thenDo start) (D.assoc (map u w) selected new)).trans
        ((congrArg (fun r => start ≫ₛ map u w ≫ₛ r) fiber.symm).trans
          ((congrArg (D.thenDo start) (D.assoc (map u w) (map u old) last).symm).trans
            ((congrArg (fun r => start ≫ₛ r ≫ₛ last) (rise.map_comp w old).symm).trans
              ((congrArg (fun r => start ≫ₛ rise.map r ≫ₛ last) endpoint).trans (pullNamedSection_exact A u x))))))
  have left : moved ≫ₛ P.left = found ≫ₛ P.left :=
    (read a (reindexEndpointDisplay_left A u) (writtenBoundary_left A a b)).trans (writtenBoundary_left B a' b').symm
  have right : moved ≫ₛ P.right = found ≫ₛ P.right :=
    (read b (reindexEndpointDisplay_right A u) (writtenBoundary_right A a b)).trans (writtenBoundary_right B a' b').symm
  have agrees : (found ≫ₛ P.left) ≫ₛ FibrantSlice.toTerminal (writtenDisplay (new A u)) =
      (found ≫ₛ P.right) ≫ₛ FibrantSlice.toTerminal (writtenDisplay (new A u)) :=
    (FibrantSlice.toTerminal_unique _).trans (FibrantSlice.toTerminal_unique _).symm
  exact (P.unique _ _ agrees moved left right).trans (P.unique _ _ agrees found rfl rfl).symm

end
end SyntacticCwF.HoTTComprehension.Judgmental.Identities
