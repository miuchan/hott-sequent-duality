import CubicalSignatureSimplicialKanFibreInvariant

namespace NatCubical.Glue.Sections.SignatureSimplicialRightProperInversion

open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Inverse)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.GuardedCarrierReflection
open SignatureSimplicialRealization (Simplicial)
open SignatureSimplicialDependentSections (pullback left right pullMap)
open SignatureSimplicialFibreFromBaseVertex (swap swapInverse realizedPullAnodyne)
open SignatureSimplicialHornCompletion (factorizes left_lifts right_kan)
open SignatureSimplicialFibrantReduction (nativeRealization)
open SignatureSimplicialFibrationRecognition (trivialOfInverted)
open SignatureSimplicialTrivialExtension (Trivial pullbackTrivial)
open SignatureSimplicialTrivialInversion (inverseInRealization)
open SignatureSimplicialHornGridAttachment (basicProducts)

universe u
noncomputable section

variable {A B C E : Simplicial.{u}} (p : Simplicial.Map E B)
  {g : Simplicial.Map A B} {h : Simplicial.Map C B} (f : Simplicial.Map A C) (over : f.thenMap h = g)

private def namePullback : Simplicial.Map (pullback f (right p h)) (pullback p g) where
  apply x := ⟨(x.val.2.val.1, x.val.1),
    x.val.2.property.trans ((congrArg h.apply x.property).symm.trans (congrArg (fun map => map.apply x.val.1) over))⟩
  natural _ _ := rfl

private def readPullback : Simplicial.Map (pullback p g) (pullback f (right p h)) where
  apply x := ⟨(x.val.2, ⟨(x.val.1, f.apply x.val.2),
    x.property.trans (congrArg (fun map => map.apply x.val.2) over).symm⟩), rfl⟩
  natural a x := Subtype.ext (Prod.ext rfl (Subtype.ext (Prod.ext rfl (f.natural a x.val.2))))

private def readInverse : Inverse (E := Simplicial.category) (readPullback p f over) :=
  ⟨namePullback p f over, rfl,
    Simplicial.Map.ext (fun x => Subtype.ext (Prod.ext rfl (Subtype.ext (Prod.ext rfl x.property))))⟩

/-- A reindexed trivial fibration has the actual two-coordinate map
    inverted, by the strict pullback chart. -/
def realizedPullTrivial (trivial : Trivial f) :
    Inverse (nativeRealization.functor.map (pullMap p f over)) := by
  let old := readInverse p f over
  let reindex := right f (right p h)
  have first : Inverse (nativeRealization.functor.map (readPullback p f over)) :=
    nativeRealization.strictInverse _ old.inv old.forward_inv old.inv_forward
  have second : Inverse (nativeRealization.functor.map reindex) :=
    inverseInRealization reindex nativeRealization (pullbackTrivial f (right p h) trivial)
  have exactMap : (readPullback p f over).thenMap reindex = pullMap p f over := rfl
  exact exactMap ▸ nativeRealization.composed first second

/-- The actual pullback of any inverted base map along a Kan
    fibration is inverted. Factor the base map and pull back its
    anodyne and trivial parts separately. -/
def realizedPullInverted (kan : SignatureSimplicialHorn.Kan p) (inverted : Inverse (nativeRealization.functor.map f)) :
    Inverse (nativeRealization.functor.map (pullMap p f over)) := by
  let r := nativeRealization.functor
  let i := SignatureSimplicialHornCompletion.left f
  let q := SignatureSimplicialHornCompletion.right f
  let middle := q.thenMap h
  have reads : i.thenMap middle = g :=
    (congrArg (·.thenMap h) (factorizes f)).trans over
  have leftInv : Inverse (r.map i) :=
    SignatureSimplicialCompletionInversion.inverseFromLifts _ basicProducts
      (fun test witness => left_lifts f test (Classical.choice witness))
  let cat := SignatureSimplicialKanHomotopyCategory.category
  have square : cat.thenDo (cat.id _) (r.map f) = cat.thenDo (r.map i) (r.map q) :=
    (cat.id_then _).trans ((congrArg r.map (factorizes f).symm).trans (r.map_comp i q))
  have rightInv : Inverse (r.map q) :=
    InvertibleSquare.bottom square leftInv inverted ⟨_, cat.id_then _, cat.id_then _⟩
  have rightTrivial : Trivial q := fun {_ _} test mono => trivialOfInverted q (right_kan f) rightInv test mono
  have lower := realizedPullAnodyne p i reads kan (fun test kan => left_lifts f test kan)
  have upper := realizedPullTrivial p (g := middle) (h := h) q rfl rightTrivial
  have same : (pullMap p i reads).thenMap (pullMap p q (g := middle) (h := h) rfl) = pullMap p f over := by
    apply Simplicial.Map.ext
    intro rank point
    exact Subtype.ext (Prod.ext rfl (congrArg (fun map => map.apply point.val.2) (factorizes f)))
  exact same ▸ nativeRealization.composed lower upper

end

section Projection

set_option maxHeartbeats 1200000 in
/-- The first projection of a Kan pullback is inverted when the map
    along which it is pulled back is inverted. -/
noncomputable def realizedForgetBase {B C E : Simplicial.{u}} (p : Simplicial.Map E B) (g : Simplicial.Map C B)
    (kan : SignatureSimplicialHorn.Kan p) (inverted : Inverse (nativeRealization.functor.map g)) :
    Inverse (nativeRealization.functor.map (left p g)) := by
  let stay := Simplicial.Map.identity B
  let forget := left p stay
  let read : Simplicial.Map E (pullback p stay) :=
    ⟨fun x => ⟨(x, p.apply x), rfl⟩, fun a x => Subtype.ext (Prod.ext rfl (p.natural a x))⟩
  have first := realizedPullInverted p (g := g) (h := stay) g rfl kan inverted
  have next : Inverse (nativeRealization.functor.map forget) := nativeRealization.strictInverse forget read
    (Simplicial.Map.ext fun x => Subtype.ext (Prod.ext rfl x.property)) rfl
  have reads : (pullMap p g (h := stay) rfl).thenMap forget = left p g := rfl
  exact reads ▸ nativeRealization.composed first next

end Projection
end NatCubical.Glue.Sections.SignatureSimplicialRightProperInversion
