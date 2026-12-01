import CubicalSignatureCoherentGuardLifting

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CoherentArityModels.Laws.GuardLifting.AssignmentFamilies

open BoundSides (CubeSub Dimension)
open CoherentTableSeedComparison (space discrete)
open CubicalMaps (Iso)

universe m

variable {profile : Profile.{m}} (law : Law profile) (model : Algebra profile)

abbrev Matched := {component : ComponentEnv ((reflect profile).obj model) law.Variable //
  ComponentPremises law model component}

/-- Matched component assignments are discrete under all signed
    substitutions. -/
abbrev componentBase : Presheaf.{m} where
  At _ := Matched law model
  restrict value _ := value
  identity _ := rfl
  compose _ _ _ := rfl
  congruent := by intros; rfl

private theorem sigma_ext {P : Type m} (index : P → Matched law model) {d : Nat}
    {first next : Σ key : P, CubeSolution law model (index key).val d}
    (same : first.1 = next.1) (envs : first.2.environment = next.2.environment) : first = next := by
  rcases first with ⟨first,source⟩
  rcases next with ⟨next,target⟩
  change first = next at same
  subst next
  exact congrArg (Sigma.mk first) (CubeSolution.ext envs)

/-- Moving to the equal component changes only the proof fields.
    The complete cubical variable environment stays literal. -/
private def readAt {first next : Matched law model} {d : Nat} (same : first = next)
    (cube : CubeSolution law model first.val d) : CubeSolution law model next.val d :=
  ⟨cube.environment,cube.assigns.trans (congrArg Subtype.val same),cube.checked⟩

/-- The total guard presheaf records the matched component assignment
    together with the actual simultaneous solution cube at it. -/
abbrev totalSolutions : Presheaf.{m} where
  At d := Σ selected : Matched law model, CubeSolution law model selected.val d
  restrict value sub := ⟨value.1,value.2.restrict sub⟩
  identity value := sigma_ext law model id rfl
    (congrArg CubeSolution.environment ((cubeSolutions law model value.1.val).identity value.2))
  compose value first next := sigma_ext law model id rfl
    (congrArg CubeSolution.environment ((cubeSolutions law model value.1.val).compose value.2 first next))
  congruent := by
    intro d e value first next same
    exact sigma_ext law model id rfl
      (congrArg CubeSolution.environment ((cubeSolutions law model value.1.val).congruent value.2 same))

def totalProjection : Map (totalSolutions law model) (componentBase law model) :=
  ⟨Sigma.fst, fun _ _ => rfl⟩

/-- Partial solutions over a specified component are partial cubes
    of its actual solution fibre. Naturality uses the very same
    environments on the two overlapping faces. -/
def partialAt {d : Nat} (component : Matched law model) (extent : Extent d)
    (wall : Partial (totalSolutions law model) extent)
    (over : CubeLifting.OnCube (totalProjection law model) component wall) :
    Partial (cubeSolutions law model component.val) extent where
  value sub visible := readAt law model (over sub visible) (wall.value sub visible).2
  natural sub next visible later :=
    CubeSolution.ext (congrArg (fun cube => cube.2.environment) (wall.natural sub next visible later))
  congruent same visible later :=
    CubeSolution.ext (congrArg (fun cube => cube.2.environment) (wall.congruent same visible later))

/-- Simultaneous label solvability at every matched assignment gives
    the actual relative CCHM fills of the total projection. -/
noncomputable def totalFillers (cof : Cofibrations) (available : LiftsGuards law model) :
    CubeLifting.HasFillers (totalProjection law model) cof := by
  intro d extent allowed component wall exact
  let boundary := partialAt law model component extent wall exact
  let original : CubeLifting.HasFillers (solutionProjection law model component.val) cof := solutionFillers law model component.val cof component.property
    (available component.val component.property)
  let selected := original extent allowed (PUnit.unit,fun _ => PUnit.unit) boundary (fun _ _ => rfl)
  refine ⟨⟨component,selected.value⟩,rfl,?_⟩
  intro e sub present
  exact sigma_ext law model id (exact sub present).symm
    (congrArg CubeSolution.environment (selected.agrees sub present))

private theorem noBottom {d e : Nat} (sub : CubeSub d e) (visible : (Extent.formula (.bottom : Dimension d)).holds sub) :
    False := by
  have impossible := (Extent.formula_holds (.bottom : Dimension d) sub).mp visible
  cases impossible

private def emptyBoundary (A : Presheaf.{m}) (d : Nat) : Partial A (Extent.formula (.bottom : Dimension d)) where
  value sub visible := (noBottom sub visible).elim
  natural sub _ visible _ := (noBottom sub visible).elim
  congruent {_e} {first} {_next} _ visible _ := (noBottom first visible).elim

theorem total_projection_iff :
    Nonempty (CubeLifting.HasFillers (totalProjection law model) Cofibrations.original) ↔ LiftsGuards law model := by
  constructor
  · intro certified component matched
    obtain ⟨lifts⟩ := certified
    let selected : Matched law model := ⟨component,matched⟩
    let chosen := lifts (Extent.formula (.bottom : Dimension 0)) ⟨.bottom,rfl⟩ selected
      (emptyBoundary (totalSolutions law model) 0) (fun sub visible => (noBottom sub visible).elim)
    let solution := readAt law model chosen.over chosen.value.2
    exact ⟨(solutionsIso law model component matched).forward.apply solution Fin.elim0⟩
  · intro available
    exact ⟨totalFillers law model Cofibrations.original available⟩

section BaseChange

variable {X : Presheaf.{m}} (change : Map X (componentBase law model))

/-- The signed family over an arbitrary parameter presheaf whose map
    selects the matched component at that parameter. -/
abbrev familySolutions : Presheaf.{m} where
  At d := Σ point : X.At d, CubeSolution law model (change.apply point).val d
  restrict value sub :=
    ⟨X.restrict value.1 sub,readAt law model (change.natural value.1 sub) (value.2.restrict sub)⟩
  identity value := sigma_ext law model (change.apply) (X.identity value.1)
    (congrArg CubeSolution.environment ((cubeSolutions law model (change.apply value.1).val).identity value.2))
  compose value first next := sigma_ext law model (change.apply) (X.compose value.1 first next)
    (congrArg CubeSolution.environment ((cubeSolutions law model (change.apply value.1).val).compose value.2 first next))
  congruent := by
    intro d e value first next same
    exact sigma_ext law model (change.apply) (X.congruent value.1 same)
      (congrArg CubeSolution.environment ((cubeSolutions law model (change.apply value.1).val).congruent value.2 same))

def familyProjection : Map (familySolutions law model change) X :=
  ⟨Sigma.fst,fun _ _ => rfl⟩

private def pack {d : Nat} (entry : (familySolutions law model change).At d) :
    ((totalProjection law model).pullback change).At d :=
  ⟨(entry.1,⟨change.apply entry.1,entry.2⟩),rfl⟩

private def unpack {d : Nat} (entry : ((totalProjection law model).pullback change).At d) :
    (familySolutions law model change).At d :=
  ⟨entry.val.1,readAt law model entry.property entry.val.2.2⟩

/-- The dependent family is the actual cubical pullback of the total
    guard projection. Both inverse maps are signed natural. -/
def familyIso : Iso (familySolutions law model change) ((totalProjection law model).pullback change) where
  forward := ⟨pack law model change,fun point sub => Subtype.ext (Prod.ext rfl
    (sigma_ext law model id (change.natural point.1 sub) rfl))⟩
  backward := ⟨unpack law model change,fun _ _ => sigma_ext law model (change.apply) rfl rfl⟩
  backward_forward _ := sigma_ext law model (change.apply) rfl rfl
  forward_backward point := Subtype.ext (Prod.ext rfl (sigma_ext law model id point.property.symm rfl))

theorem familyProjection_exact :
    (familyIso law model change).forward.thenMap ((totalProjection law model).pullbackProjection change) =
      familyProjection law model change :=
  rfl

/-- Reindexing preserves the chosen lifts along arbitrary parameter
    maps, even if the parameter presheaf itself is not discrete. -/
noncomputable def familyFillers (cof : Cofibrations) (available : LiftsGuards law model) :
    CubeLifting.HasFillers (familyProjection law model change) cof := by
  intro d extent allowed parameter wall square
  let exact := familyIso law model change
  let original : CubeLifting.HasFillers ((totalProjection law model).pullbackProjection change) cof :=
    CubeLifting.pullback (totalFillers law model cof available) change
  let boundary := CubeLifting.mapPartial exact.forward wall
  let chosen := original extent allowed parameter boundary square
  refine ⟨exact.backward.apply chosen.value,chosen.over,?_⟩
  intro e sub visible
  exact (exact.backward.natural chosen.value sub).trans
    ((congrArg exact.backward.apply (chosen.agrees sub visible)).trans (exact.backward_forward (wall.value sub visible)))

def forgetParameter : Map (familySolutions law model change) (totalSolutions law model) :=
  ⟨fun point => ⟨change.apply point.1,point.2⟩,
    fun point sub => sigma_ext law model id (change.natural point.1 sub) rfl⟩

/-- Lifts can also be built with solutions only for the reached
    component assignments. Other matched assignments may have no solutions. -/
noncomputable def reachedFillers (cof : Cofibrations)
    (available : ∀ {d : Nat} (point : X.At d), Nonempty (LabelsSolving law model (change.apply point).val)) :
    CubeLifting.HasFillers (familyProjection law model change) cof := by
  intro d extent allowed parameter wall square
  let matched := change.apply parameter
  let totalBoundary := CubeLifting.mapPartial (forgetParameter law model change) wall
  have compatible : CubeLifting.OnCube (totalProjection law model) matched totalBoundary := by
    intro e sub visible
    exact (congrArg (change.apply (d := e)) (square sub visible)).trans (change.natural parameter sub).symm
  let boundary := partialAt law model matched extent totalBoundary compatible
  let fibre : CubeLifting.HasFillers (solutionProjection law model matched.val) cof :=
    solutionFillers law model matched.val cof matched.property (available parameter)
  let chosen := fibre extent allowed (PUnit.unit,fun _ => PUnit.unit) boundary (fun _ _ => rfl)
  refine ⟨⟨parameter,chosen.value⟩,rfl,?_⟩
  intro e sub visible
  exact sigma_ext law model (change.apply) (square sub visible).symm
    (congrArg CubeSolution.environment (chosen.agrees sub visible))

/-- The exact feasibility test for the reindexed family inspects
    only the component assignments reached by actual vertices of X. -/
theorem family_projection_iff :
    Nonempty (CubeLifting.HasFillers (familyProjection law model change) Cofibrations.original) ↔
      ∀ point : X.At 0, Nonempty (LabelsSolving law model (change.apply point).val) := by
  constructor
  · rintro ⟨lifts⟩ point
    let chosen := lifts (Extent.formula (.bottom : Dimension 0)) ⟨.bottom,rfl⟩ point
      (emptyBoundary (familySolutions law model change) 0) (fun sub visible => (noBottom sub visible).elim)
    let cube := readAt law model (congrArg (change.apply (d := 0)) chosen.over) chosen.value.2
    exact ⟨(solutionsIso law model (change.apply point).val (change.apply point).property).forward.apply cube Fin.elim0⟩
  · intro atVertices
    refine ⟨reachedFillers law model change Cofibrations.original ?_⟩
    intro d point
    let sub := VertexLabelKernel.vertexSub (fun _ : Fin d => false)
    have same : change.apply point = change.apply (X.restrict point sub) := change.natural point sub
    let witness := atVertices (X.restrict point sub)
    exact Eq.mpr (congrArg (fun matched : Matched law model => Nonempty (LabelsSolving law model matched.val)) same) witness

end BaseChange

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CoherentArityModels.Laws.GuardLifting.AssignmentFamilies
