import SyntacticCwFHoTTJudgmentalIdentities
import SyntacticCwFHoTTJudgmentalFibrantSliceHammockChange

namespace SyntacticCwF.HoTTComprehension.Judgmental.Identities

open FibrantSlice (sectionHammockInverse)
open HammockRoofWords (sectionToHammock)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.OperationalHypercovers
  (Pullback)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization
  (Inverse)
open NatCubical.Glue.Sections.SignatureSimplicialFibrantReduction (nativeRealization)

variable {Γ Δ : TelescopeContext}

private def presentation (A : TypeAt Γ) : PresentedDisplay (classOf (project A)) :=
  let tower := @Telescope.snoc HoTTComprehension.comprehension Γ Γ .empty A
  ⟨extend A, tower, category.id _, ⟨category.id _, category.id_then _, category.id_then _⟩,
    (category.id_then (classOf tower.projection)).trans (congrArg classOf (contexts.then_id (project A)))⟩

/-- The fibrant object presented by the exact original typed declaration. -/
def writtenDisplay (A : TypeAt Γ) : FibrantSlice.Object Γ :=
  ⟨extend A, classOf (project A), ⟨presentation A⟩⟩

/-- The pullback of the original path display at the two written
    endpoints. Its section roof comparison uses the actual left leg. -/
noncomputable def fixedEndpointObject (A : Family Γ) (a b : Member A) : FibrantSlice.Object Γ :=
  writtenDisplay (pullType (pathType (familyRepresentative A)) (endpointTuple A a b))

theorem fixedEndpointObject_left (A : Family Γ) (a b : Member A) :
    (fixedEndpointObject A a b).projection = (fixedEndpointSquare A a b).left := rfl

theorem fixedEndpointObject_identity (A : Family Γ) (a b : Member A) :
    fixedEndpointObject A a b = writtenDisplay (written A a b) :=
  congrArg writtenDisplay (fixedType A a b)

/-- The actual selected pullback in the fibrant slice agrees, by a
    strict inverse over the new base, with the displayed substitution
    of the original declaration. -/
noncomputable def reindexWritten (A : TypeAt Γ) (u : Hom Δ Γ) :
    FibrantSlice.Arrow (FibrantSlice.BaseChange.object (classOf u) (writtenDisplay A))
      (writtenDisplay (pullType A u)) := by
  let square := comparePullbacks (FibrantSlice.BaseChange.selected (classOf u) (writtenDisplay A)).square
    (displayPullback A u)
  exact ⟨square.forward, square.readsLeft⟩

/-- The reverse map is the other comparison of the same literal
    pullbacks, preserving the old whole presentation as well. -/
noncomputable def reindexWrittenInverse (A : TypeAt Γ) (u : Hom Δ Γ) :
    Inverse (E := FibrantSlice.category Δ) (reindexWritten A u) := by
  let actual := (FibrantSlice.BaseChange.selected (classOf u) (writtenDisplay A)).square
  let writtenSquare := displayPullback A u
  let square := comparePullbacks actual writtenSquare
  let back := (comparePullbacks writtenSquare actual).forward
  have left : comp back actual.left = writtenSquare.left := (comparePullbacks writtenSquare actual).readsLeft
  exact ⟨⟨back, left⟩, FibrantSlice.Arrow.ext square.inverse.forward_inv,
    FibrantSlice.Arrow.ext square.inverse.inv_forward⟩

theorem reindexWritten_right (A : TypeAt Γ) (u : Hom Δ Γ) :
    comp (reindexWritten A u).value (displayPullback A u).right =
      (FibrantSlice.BaseChange.selected (classOf u) (writtenDisplay A)).square.right :=
  (comparePullbacks (FibrantSlice.BaseChange.selected (classOf u) (writtenDisplay A)).square
    (displayPullback A u)).readsRight

variable {X : TelescopeContext}

/-- The displayed path family over an arbitrary written pair of sections
    with their common base retained. -/
def relativeEndpointDisplay (A : TypeAt Γ) (u : Hom X Γ) (left right : Over A u) : FibrantSlice.Object X :=
  writtenDisplay (pullType (pathType A) (pairedOver A u left right))

theorem relativeEndpointDisplay_reads (A : TypeAt Γ) (u : Hom X Γ) (left right : Over A u) :
    relativeEndpointDisplay A u left right = writtenDisplay (identityOver A u left right) :=
  congrArg writtenDisplay (identityOver_reads A u left right)

/-- Reindexing the path display for a prescribed endpoint pair gives
    the actual path display of the reindexed pair in the new slice.
    The same calculation applies when the endpoint type is itself an
    identity type. -/
theorem reindexRelativeEndpointDisplay (A : TypeAt Γ) (u : Hom X Γ)
    (left right : Over A u) (v : Hom Δ X) :
    ∃ f : FibrantSlice.Arrow (FibrantSlice.BaseChange.object (classOf v) (relativeEndpointDisplay A u left right))
      (relativeEndpointDisplay A (thenDo v u) (left.pull v) (right.pull v)),
      Nonempty (Inverse (E := FibrantSlice.category Δ) f) := by
  let original := pullType (pathType A) (pairedOver A u left right)
  have reads : writtenDisplay (pullType original v) =
      relativeEndpointDisplay A (thenDo v u) (left.pull v) (right.pull v) :=
    congrArg writtenDisplay ((pullType_comp _ _ _).trans
      (congrArg (pullType (pathType A)) (pairedOver_pull A u left right v)))
  rw [← reads]
  exact ⟨reindexWritten original v, ⟨reindexWrittenInverse original v⟩⟩

/-- An internal iterated identity at any finite depth is realized using
    the original section roofs of its last literal path display. -/
noncomputable def Boundary.sectionDisplay {n : Nat} {A : Family Γ} : Boundary Γ n A → FibrantSlice.Object Γ
  | .base A => writtenDisplay (familyRepresentative A)
  | .next _ a b => fixedEndpointObject _ a b

theorem Boundary.nextSectionDisplay {n : Nat} {A : Family Γ} (prior : Boundary Γ n A) (a b : Member A) :
    (.next prior a b : Boundary Γ (n+1) (form A a b)).sectionDisplay = writtenDisplay (written A a b) :=
  fixedEndpointObject_identity A a b

noncomputable def Boundary.sectionHammockInverse {n : Nat} {A : Family Γ} (boundary : Boundary Γ n A) :
    Inverse (nativeRealization.functor.map (sectionToHammock boundary.sectionDisplay)) :=
  FibrantSlice.sectionHammockInverse boundary.sectionDisplay

end SyntacticCwF.HoTTComprehension.Judgmental.Identities
