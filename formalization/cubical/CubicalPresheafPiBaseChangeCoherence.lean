import CubicalPresheafPiBaseChange

namespace NatCubical.Glue.Sections.FamilyMap

theorem Lift.thenLift_liftKan
    {X Y Z S T U : Presheaf} {a : Map X Y} {b : Map Y Z}
    {s : Map S X} {t : Map T Y} {u : Map U Z}
    {first : FamilyMap s t a} {second : FamilyMap t u b}
    (left : first.Lift) (right : second.Lift) (kan : Kan cof u) :
    (left.thenLift right).liftKan kan = left.liftKan (right.liftKan kan) :=
  ((left.thenLift right).liftKan_unique kan _
    (Preserves.thenFamily (left.liftKan_preserves (right.liftKan kan)) (right.liftKan_preserves kan))).symm

end NatCubical.Glue.Sections.FamilyMap

namespace NatCubical.Glue.Sections.DependentProduct

open BoundSides (CubeSub)

universe u₀ v₀ w₀ u₁ v₁ w₁ u₂ v₂ w₂

section Identity

variable {context : Presheaf.{u₀}} {domain : Presheaf.{v₀}} {codomain : Presheaf.{w₀}}
  {a : Map domain context} {b : Map codomain domain}

/-- The Cartesian identity on the domain and codomain induces the actual
identity comparison of section presheaves, for any choice of identity lift. -/
theorem productMap_identity (lift : (FamilyMap.identityFamily a).Lift) :
    productMap (FamilyMap.identityFamily a) (FamilyMap.identityFamily b) lift =
      FamilyMap.identityFamily (displayed a b).projection := by
  apply FamilyMap.equal_of_value_eq
  intro d value
  refine Sigma.ext rfl (heq_of_eq ?_)
  apply Section.ext
  intro e sub arg named
  exact mappedSection_apply (FamilyMap.identityFamily a) (FamilyMap.identityFamily b) lift
    value.2 sub arg named named

end Identity

section Composition

variable {context₀ : Presheaf.{u₀}} {domain₀ : Presheaf.{v₀}} {codomain₀ : Presheaf.{w₀}}
  {context₁ : Presheaf.{u₁}} {domain₁ : Presheaf.{v₁}} {codomain₁ : Presheaf.{w₁}}
  {context₂ : Presheaf.{u₂}} {domain₂ : Presheaf.{v₂}} {codomain₂ : Presheaf.{w₂}}
  {a₀ : Map domain₀ context₀} {b₀ : Map codomain₀ domain₀}
  {a₁ : Map domain₁ context₁} {b₁ : Map codomain₁ domain₁}
  {a₂ : Map domain₂ context₂} {b₂ : Map codomain₂ domain₂}
  {change₂₁ : Map context₂ context₁} {change₁₀ : Map context₁ context₀}
  (domain₂₁ : FamilyMap a₂ a₁ change₂₁) (codomain₂₁ : FamilyMap b₂ b₁ domain₂₁.value)
  (domain₁₀ : FamilyMap a₁ a₀ change₁₀) (codomain₁₀ : FamilyMap b₁ b₀ domain₁₀.value)
  (lift₂₁ : domain₂₁.Lift) (lift₁₀ : domain₁₀.Lift)
  (lift₂₀ : (domain₂₁.thenFamily domain₁₀).Lift)

/-- Mapping a section through the composite squares equals mapping it
through the two squares in succession. Evaluate both at the image of one
actual newest argument lifted from the old argument along the composite. -/
theorem mappedSection_then {parameter : context₂.At d} (function : Section a₂ b₂ parameter) :
    mappedSection (domain₂₁.thenFamily domain₁₀) (codomain₂₁.thenFamily codomain₁₀) lift₂₀ function =
      mappedSection domain₁₀ codomain₁₀ lift₁₀ (mappedSection domain₂₁ codomain₂₁ lift₂₁ function) := by
  apply Section.ext
  intro e sub arg named
  let domain₂₀ := domain₂₁.thenFamily domain₁₀
  let codomain₂₀ := codomain₂₁.thenFamily codomain₁₀
  let change₂₀ := change₂₁.thenMap change₁₀
  let localArg := lift₂₀.lift (context₂.restrict parameter sub) arg (named.trans (change₂₀.natural parameter sub))
  let middle := domain₂₁.value.apply localArg
  let old := domain₁₀.value.apply middle
  have localAt : a₂.apply localArg = context₂.restrict parameter sub :=
    lift₂₀.lift_parameter _ _ _
  have middleAt : a₁.apply middle = context₁.restrict (change₂₁.apply parameter) sub :=
    (domain₂₁.over localArg).trans ((congrArg change₂₁.apply localAt).trans (change₂₁.natural parameter sub).symm)
  have oldEq : old = arg := lift₂₀.lift_value _ _ _
  have oldAt : a₀.apply old = context₀.restrict (change₂₀.apply parameter) sub :=
    (congrArg a₀.apply oldEq).trans named
  let direct := mappedSection domain₂₀ codomain₂₀ lift₂₀ function
  let step := mappedSection domain₂₁ codomain₂₁ lift₂₁ function
  let sequential := mappedSection domain₁₀ codomain₁₀ lift₁₀ step
  have evaluateDirect : direct.apply sub old oldAt = codomain₂₀.value.apply (function.apply sub localArg localAt) :=
    mappedSection_apply domain₂₀ codomain₂₀ lift₂₀ function sub localArg localAt oldAt
  have evaluateSteps : sequential.apply sub old oldAt = codomain₂₀.value.apply (function.apply sub localArg localAt) :=
    (mappedSection_apply domain₁₀ codomain₁₀ lift₁₀ step sub middle middleAt oldAt).trans
      (congrArg codomain₁₀.value.apply
        (mappedSection_apply domain₂₁ codomain₂₁ lift₂₁ function sub localArg localAt middleAt))
  exact (direct.apply_arg_eq sub oldEq.symm named oldAt).trans
    (evaluateDirect.trans (evaluateSteps.symm.trans (sequential.apply_arg_eq sub oldEq oldAt named)))

/-- The comparison is strictly functorial as a family map. The result
allows any witness of the lifting property of the composite domain square. -/
theorem productMap_then :
    productMap (domain₂₁.thenFamily domain₁₀) (codomain₂₁.thenFamily codomain₁₀) lift₂₀ =
      (productMap domain₂₁ codomain₂₁ lift₂₁).thenFamily (productMap domain₁₀ codomain₁₀ lift₁₀) := by
  apply FamilyMap.equal_of_value_eq
  intro d value
  exact Sigma.ext rfl (heq_of_eq
    (mappedSection_then domain₂₁ codomain₂₁ domain₁₀ codomain₁₀ lift₂₁ lift₁₀ lift₂₀ value.2))

/-- Once the comparison maps are identified, their actual pullback lifts
also agree. This covers independently chosen witnesses for the outer squares. -/
theorem productLift_then (codomainLift₂₁ : codomain₂₁.Lift) (codomainLift₁₀ : codomain₁₀.Lift)
    (codomainLift₂₀ : (codomain₂₁.thenFamily codomain₁₀).Lift) :
    HEq (productLift (domain₂₁.thenFamily domain₁₀) (codomain₂₁.thenFamily codomain₁₀) lift₂₀ codomainLift₂₀)
      ((productLift domain₂₁ codomain₂₁ lift₂₁ codomainLift₂₁).thenLift
        (productLift domain₁₀ codomain₁₀ lift₁₀ codomainLift₁₀)) := by
  let direct := productLift (domain₂₁.thenFamily domain₁₀) (codomain₂₁.thenFamily codomain₁₀) lift₂₀ codomainLift₂₀
  let sequential := (productLift domain₂₁ codomain₂₁ lift₂₁ codomainLift₂₁).thenLift
    (productLift domain₁₀ codomain₁₀ lift₁₀ codomainLift₁₀)
  have same := productMap_then domain₂₁ codomain₂₁ domain₁₀ codomain₁₀ lift₂₁ lift₁₀ lift₂₀
  have sameType := congrArg (fun map => map.Lift) same
  exact (cast_heq sameType direct).symm.trans
    (heq_of_eq (FamilyMap.Lift.proofs_unique (cast sameType direct) sequential))

/-- Pulling the chosen product Kan back through the composite or through
each comparison in order gives equal Kan structures on the source. -/
theorem productLift_liftKan_then (codomainLift₂₁ : codomain₂₁.Lift) (codomainLift₁₀ : codomain₁₀.Lift)
    (codomainLift₂₀ : (codomain₂₁.thenFamily codomain₁₀).Lift)
    (oldKan : Kan cof (displayed a₀ b₀).projection) :
    (productLift (domain₂₁.thenFamily domain₁₀) (codomain₂₁.thenFamily codomain₁₀) lift₂₀ codomainLift₂₀).liftKan oldKan =
      (productLift domain₂₁ codomain₂₁ lift₂₁ codomainLift₂₁).liftKan
        ((productLift domain₁₀ codomain₁₀ lift₁₀ codomainLift₁₀).liftKan oldKan) := by
  let direct := productMap (domain₂₁.thenFamily domain₁₀) (codomain₂₁.thenFamily codomain₁₀) lift₂₀
  let sequential := (productMap domain₂₁ codomain₂₁ lift₂₁).thenFamily (productMap domain₁₀ codomain₁₀ lift₁₀)
  have commute (first next : FamilyMap (displayed a₂ b₂).projection (displayed a₀ b₀).projection
      (change₂₁.thenMap change₁₀)) (same : first = next) (left : first.Lift) (right : next.Lift) :
      left.liftKan oldKan = right.liftKan oldKan := by
    subst next
    rw [left.proofs_unique right]
  let firstLift := productLift domain₂₁ codomain₂₁ lift₂₁ codomainLift₂₁
  let secondLift := productLift domain₁₀ codomain₁₀ lift₁₀ codomainLift₁₀
  exact (commute direct sequential (productMap_then domain₂₁ codomain₂₁ domain₁₀ codomain₁₀ lift₂₁ lift₁₀ lift₂₀)
    (productLift (domain₂₁.thenFamily domain₁₀) (codomain₂₁.thenFamily codomain₁₀) lift₂₀ codomainLift₂₀)
    (firstLift.thenLift secondLift)).trans (firstLift.thenLift_liftKan secondLift oldKan)

end Composition

end NatCubical.Glue.Sections.DependentProduct
