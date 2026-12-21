import SyntacticCwFHoTTJudgmentalIdentityHammockFibre
import SyntacticCwFHammockEndpointProduct

namespace SyntacticCwF.HoTTComprehension.Judgmental.Identities

open FibrantSlice (Object acyclicRoofHammockInverse)
open HammockRoofWords (sliceMarking sliceAcyclicRefinement_marked)
open SyntacticCwF.Hammock (mappingSpace forward forward_comp forward_id right_unit associative)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.OperationalHypercovers
  (Pullback)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization
  (Inverse)
open NatCubical.Glue.Sections.SignatureSimplicialRealization (Simplicial)
open NatCubical.Glue.Sections.SignatureSimplicialMappingObject (product)
open NatCubical.Glue.Sections.SignatureSimplicialFibrantReduction (nativeRealization)
open NatCubical.Glue.Sections.SignatureSimplicialProductRealization (pair)

variable {Γ : TelescopeContext}

private abbrev D := Judgmental.category
local infixr:70 " ≫ " => Judgmental.comp
local infixr:70 " ≫ₛ " => FibrantSlice.Arrow.thenMap

/-- The endpoint telescope retains the actual product universal property
    of its written projections after judgmental quotienting. -/
noncomputable def endpointPullbackImage (A : TypeAt Γ) :
    PullbackImage (endpointPullback A) :=
  (projectionPullbackImage A (project A)).compare (endpointPullback A)

private abbrev base (Γ : TelescopeContext) := FibrantSlice.terminal Γ
private abbrev toBase (A : TypeAt Γ) := FibrantSlice.toTerminal (writtenDisplay A)

/-- The original ordered endpoint telescope is the actual section-family
    product in the fibrant slice over the written base. -/
noncomputable def writtenEndpointProduct (A : TypeAt Γ) :
    Pullback (D := FibrantSlice.category Γ) (toBase A) (toBase A) := by
  let E := writtenDisplay A
  let P := endpointObject A
  let image := endpointPullbackImage A
  let ambient := image.pullback
  let choose {Z : Object Γ} (first next : FibrantSlice.Arrow Z E) : FibrantSlice.Arrow Z P :=
    let agrees : first.value ≫ classOf (project A) = next.value ≫ classOf (project A) :=
      first.over.trans next.over.symm
    let name := ambient.lift first.value next.value agrees
    have read : name ≫ classOf (leftEndpoint A) = first.value := ambient.lift_left first.value next.value agrees
    have triangle : name ≫ classOf (leftEndpoint A) ≫ classOf (project A) = Z.projection :=
      (D.assoc name (classOf (leftEndpoint A)) (classOf (project A))).symm.trans
        ((congrArg (· ≫ classOf (project A)) read).trans first.over)
    ⟨name, triangle⟩
  exact
    { apex := P
      left := endpointLeft A
      right := endpointRight A
      square := FibrantSlice.Arrow.ext ambient.square
      lift := fun first next _ => choose first next
      lift_left := fun first next _ => FibrantSlice.Arrow.ext
        (ambient.lift_left first.value next.value (first.over.trans next.over.symm))
      lift_right := fun first next _ => FibrantSlice.Arrow.ext
        (ambient.lift_right first.value next.value (first.over.trans next.over.symm))
      unique := fun first next _ candidate leftRead rightRead => FibrantSlice.Arrow.ext
        (ambient.unique first.value next.value (first.over.trans next.over.symm) candidate.value
          (congrArg FibrantSlice.Arrow.value leftRead) (congrArg FibrantSlice.Arrow.value rightRead)) }

theorem writtenEndpointProduct_left (A : TypeAt Γ) : (writtenEndpointProduct A).left = endpointLeft A := rfl

theorem writtenEndpointProduct_right (A : TypeAt Γ) : (writtenEndpointProduct A).right = endpointRight A := rfl

/-- The actual written reflexivity substitution over the fixed base. -/
noncomputable def writtenReflexivity (A : TypeAt Γ) :
    FibrantSlice.Arrow (writtenDisplay A) (wholePathObject A) := by
  let refl := classOf (relativePath A).refl
  let ends := classOf (project (pathType A))
  let left := classOf (leftEndpoint A)
  let proj := classOf (project A)
  have reads : refl ≫ (ends ≫ left) = D.id (extend A) :=
    congrArg classOf (relativePath A).refl_source
  refine ⟨refl, ?_⟩
  change refl ≫ ends ≫ left ≫ proj = proj
  calc
    _ = refl ≫ (ends ≫ left) ≫ proj := congrArg (refl ≫ ·) (D.assoc ends left proj).symm
    _ = (refl ≫ (ends ≫ left)) ≫ proj := (D.assoc refl (ends ≫ left) proj).symm
    _ = D.id (extend A) ≫ proj := congrArg (· ≫ proj) reads
    _ = _ := D.id_then proj

theorem writtenReflexivity_weak (A : TypeAt Γ) : FibrantSlice.Weak (writtenReflexivity A) :=
  weak_of_lifts _ (reflexivity_liftsWritten (relativeElimination A))

theorem writtenReflexivity_left (A : TypeAt Γ) :
    writtenReflexivity A ≫ₛ writtenEnds A ≫ₛ endpointLeft A = FibrantSlice.Arrow.identity (writtenDisplay A) :=
  FibrantSlice.Arrow.ext (congrArg classOf (relativePath A).refl_source)

theorem writtenReflexivity_right (A : TypeAt Γ) :
    writtenReflexivity A ≫ₛ writtenEnds A ≫ₛ endpointRight A = FibrantSlice.Arrow.identity (writtenDisplay A) :=
  FibrantSlice.Arrow.ext (congrArg classOf (relativePath A).refl_target)

/-- The one actual section hammock space of a literal display. -/
noncomputable abbrev sectionHammock (A : TypeAt Γ) :=
  mappingSpace (sliceMarking Γ) (base Γ) (writtenDisplay A)

/-- Both original endpoint projections into the same section hammock,
    evaluated on the entire reduced mapping simplicial set. -/
noncomputable def endpointPairHammock (A : TypeAt Γ) :
    Simplicial.Map (mappingSpace (sliceMarking Γ) (base Γ) (endpointObject A))
      (product (sectionHammock A) (sectionHammock A)) :=
  SyntacticCwF.Hammock.RoofProducts.hammockPair (sliceMarking Γ) (writtenEndpointProduct A)

private theorem terminalUnique {A : Object Γ} (first next : FibrantSlice.Arrow A (base Γ)) :
    first = next :=
  (FibrantSlice.toTerminal_unique first).trans (FibrantSlice.toTerminal_unique next).symm

/-- The actual original endpoint hammock realizes as the literal
    product of both section hammocks, through its original projections. -/
noncomputable def endpointPairHammockInverse (A : TypeAt Γ) :
    Inverse (nativeRealization.functor.map (endpointPairHammock A)) :=
  SyntacticCwF.Hammock.RoofProducts.hammockPairInverse (sliceMarking Γ) (FibrantSlice.hypercovers Γ)
    (writtenEndpointProduct A) terminalUnique (fun f => sliceAcyclicRefinement_marked f)
    (fun _ proof => proof.2) nativeRealization
    (acyclicRoofHammockInverse (base Γ) (endpointObject A))
    (acyclicRoofHammockInverse (base Γ) (writtenDisplay A))
    (acyclicRoofHammockInverse (base Γ) (writtenDisplay A))

/-- A named written member gives its actual section arrow in the slice. -/
noncomputable def writtenMember (A : Family Γ) (a : Member A) :
    FibrantSlice.Arrow (base Γ) (writtenDisplay (familyRepresentative A)) :=
  ⟨classOf (endpoint A a).val, congrArg classOf (endpoint A a).property⟩

theorem writtenBoundary_left (A : Family Γ) (a b : Member A) :
    writtenBoundary A a b ≫ₛ endpointLeft (familyRepresentative A) = writtenMember A a :=
  FibrantSlice.Arrow.ext (congrArg classOf (endpointTuple_source A a b))

theorem writtenBoundary_right (A : Family Γ) (a b : Member A) :
    writtenBoundary A a b ≫ₛ endpointRight (familyRepresentative A) = writtenMember A b :=
  FibrantSlice.Arrow.ext (congrArg classOf (endpointTuple_target A a b))

/-- The two actual named points in the single section mapping space. -/
noncomputable def writtenMemberHammock (A : Family Γ) (a : Member A) :
    Simplicial.Map Simplicial.Point (sectionHammock (familyRepresentative A)) :=
  forward (sliceMarking Γ) (writtenMember A a)

/-- The original graph point maps to exactly the two original section
    points, with their original hammock words. -/
theorem endpointPairHammock_boundary (A : Family Γ) (a b : Member A) :
    (boundaryHammock A a b).thenMap (endpointPairHammock (familyRepresentative A)) =
      NatCubical.Glue.Sections.SignatureSimplicialProductRealization.pair (writtenMemberHammock A a) (writtenMemberHammock A b) := by
  apply Simplicial.Map.ext
  intro n point
  cases point
  exact Prod.ext
    ((forward_comp (sliceMarking Γ) (writtenBoundary A a b) (endpointLeft (familyRepresentative A))).trans
      (congrArg (fun edge => (forward (sliceMarking Γ) edge).apply PUnit.unit) (writtenBoundary_left A a b)))
    ((forward_comp (sliceMarking Γ) (writtenBoundary A a b) (endpointRight (familyRepresentative A))).trans
      (congrArg (fun edge => (forward (sliceMarking Γ) edge).apply PUnit.unit) (writtenBoundary_right A a b)))

end SyntacticCwF.HoTTComprehension.Judgmental.Identities
