import CubicalPresheafPathBaseChange

namespace NatCubical.Glue.Sections.FamilyMap

def identityLift {source target : Presheaf} (over : Map source target) : (identityFamily over).Lift where
  lift _ value _ := value
  lift_parameter _ _ named := named
  lift_value _ _ _ := rfl
  ext _ same := same

end NatCubical.Glue.Sections.FamilyMap

namespace NatCubical.Glue.Sections.PathLine

open BoundSides (CubeSub Dimension)

universe u v w x y

variable {original : Presheaf.{u}} {first : Presheaf.{v}} {next : Presheaf.{w}}
  {family : Presheaf.{x}} {context : Presheaf.{y}} {over : Map family context}
  (data : PathLine original over) (change : Map first original)

private def canonicalLine : LinePull data change (Map.identityMap context) where
  line parameter := data.line (change.apply parameter)
  natural parameter sub := (data.natural (change.apply parameter) sub).trans
    (congrArg data.line (change.natural parameter sub))
  over _ := rfl

/-- The Cartesian comparison over precomposition of the parameter
presheaf. Its member map retains the full moving path value. -/
def precomposeMap : FamilyMap (data.precompose change).displayed.projection data.displayed.projection change :=
  (canonicalLine data change).pathMap (FamilyMap.identityFamily over) (FamilyMap.identityLift over)

def precomposeLift : (data.precomposeMap change).Lift :=
  (canonicalLine data change).pathLift (FamilyMap.identityFamily over) (FamilyMap.identityLift over)

theorem precomposeMap_member {d : Nat} (value : (data.precompose change).displayed.total.At d) :
    ((data.precomposeMap change).value.apply value).2.value = value.2.value :=
  rfl

theorem precomposeMap_evaluate {d : Nat} (value : (data.precompose change).displayed.total.At d)
    (whereAt : Dimension d) :
    ((data.precomposeMap change).value.apply value).2.evaluate whereAt = value.2.evaluate whereAt :=
  rfl

theorem precomposeLift_evaluate {d : Nat} (site : first.At d) (value : data.displayed.total.At d)
    (named : data.displayed.projection.apply value = change.apply site) (whereAt : Dimension d) :
    ((data.precomposeLift change).lift site value named).2.evaluate whereAt = value.2.evaluate whereAt := by
  rcases value with ⟨parameter, member⟩
  change parameter = change.apply site at named
  subst parameter
  rfl

theorem precomposeMap_preserves (ambient : Kan Cofibrations.original over) :
    (data.precomposeMap change).Preserves ((data.precompose change).kan ambient) (data.kan ambient) :=
  (canonicalLine data change).pathMap_preserves (FamilyMap.identityFamily over) (FamilyMap.identityLift over)
    (FamilyMap.identity_preserves ambient)

theorem precompose_liftKan (ambient : Kan Cofibrations.original over) :
    (data.precompose change).kan ambient = (data.precomposeLift change).liftKan (data.kan ambient) :=
  (data.precomposeLift change).liftKan_unique (data.kan ambient) ((data.precompose change).kan ambient)
    (data.precomposeMap_preserves change ambient)

theorem precompose_identity : data.precompose (Map.identityMap original) = data := by
  cases data
  rfl

theorem precompose_then (further : Map next first) :
    (data.precompose change).precompose further = data.precompose (further.thenMap change) :=
  rfl

/-- Relabelling the input by the identity precomposition gives the
identity comparison at each parameter and each whole member. -/
theorem precomposeMap_identity :
    HEq (data.precomposeMap (Map.identityMap original)) (FamilyMap.identityFamily data.displayed.projection) := by
  cases data
  apply heq_of_eq
  apply FamilyMap.equal_of_value_eq
  intro d value
  exact Sigma.ext rfl (Member.heq_value rfl rfl)

theorem precomposeMap_then (further : Map next first) :
    data.precomposeMap (further.thenMap change) =
      ((data.precompose change).precomposeMap further).thenFamily (data.precomposeMap change) := by
  apply FamilyMap.equal_of_value_eq
  intro d value
  exact Sigma.ext rfl (Member.heq_value rfl rfl)

theorem precomposeLift_then (further : Map next first) :
    HEq (data.precomposeLift (further.thenMap change))
      (((data.precompose change).precomposeLift further).thenLift (data.precomposeLift change)) := by
  let direct := data.precomposeLift (further.thenMap change)
  let sequential := ((data.precompose change).precomposeLift further).thenLift (data.precomposeLift change)
  have identified := congrArg (fun comparison => comparison.Lift) (data.precomposeMap_then change further)
  exact (cast_heq identified direct).symm.trans
    (heq_of_eq (FamilyMap.Lift.proofs_unique (cast identified direct) sequential))

theorem precomposeLift_identity :
    HEq (data.precomposeLift (Map.identityMap original)) (FamilyMap.identityLift data.displayed.projection) := by
  rcases data with ⟨line, natural, endpoint, endpointAt⟩
  let old : PathLine original over := ⟨line, natural, endpoint, endpointAt⟩
  let direct := old.precomposeLift (Map.identityMap original)
  have same : old.precomposeMap (Map.identityMap original) = FamilyMap.identityFamily old.displayed.projection :=
    eq_of_heq old.precomposeMap_identity
  have identified := congrArg (fun comparison => comparison.Lift) same
  exact (cast_heq identified direct).symm.trans
    (heq_of_eq (FamilyMap.Lift.proofs_unique (cast identified direct) (FamilyMap.identityLift old.displayed.projection)))

/-- Pullback of the original chosen Kan along the direct comparison or
both successive comparisons gives the same complete operation. -/
theorem precomposeLift_liftKan_then (further : Map next first) (ambient : Kan Cofibrations.original over) :
    (data.precomposeLift (further.thenMap change)).liftKan (data.kan ambient) =
      ((data.precompose change).precomposeLift further).liftKan
        ((data.precomposeLift change).liftKan (data.kan ambient)) := by
  rw [← data.precompose_liftKan, ← data.precompose_liftKan,
    ← (data.precompose change).precompose_liftKan]
  rfl

theorem precompose_fibrant_identity (ambient : Kan Cofibrations.original over) :
    (data.precompose (Map.identityMap original)).fibrant ambient = data.fibrant ambient :=
  congrArg (fun line : PathLine original over => line.fibrant ambient) data.precompose_identity

theorem precomposeLift_liftKan_identity (ambient : Kan Cofibrations.original over) :
    HEq ((data.precomposeLift (Map.identityMap original)).liftKan (data.kan ambient)) (data.kan ambient) := by
  rw [← data.precompose_liftKan]
  cases data
  rfl

theorem precompose_fibrant_then (further : Map next first) (ambient : Kan Cofibrations.original over) :
    ((data.precompose change).precompose further).fibrant ambient =
      (data.precompose (further.thenMap change)).fibrant ambient :=
  congrArg (fun line : PathLine next over => line.fibrant ambient) (data.precompose_then change further)

namespace LinePull

universe b₀ b₁ b₂ f₀ f₁ f₂ c₀ c₁ c₂

variable {B₀ : Presheaf.{b₀}} {B₁ : Presheaf.{b₁}} {B₂ : Presheaf.{b₂}}
  {F₀ : Presheaf.{f₀}} {F₁ : Presheaf.{f₁}} {F₂ : Presheaf.{f₂}}
  {C₀ : Presheaf.{c₀}} {C₁ : Presheaf.{c₁}} {C₂ : Presheaf.{c₂}}
  {over₀ : Map F₀ C₀} {over₁ : Map F₁ C₁} {over₂ : Map F₂ C₂}
  {base₁₀ : Map B₁ B₀} {base₂₁ : Map B₂ B₁} {context₁₀ : Map C₁ C₀} {context₂₁ : Map C₂ C₁}
  {old : PathLine B₀ over₀} (firstShape : LinePull old base₁₀ context₁₀)
  (firstAmbient : FamilyMap over₁ over₀ context₁₀) (firstLift : firstAmbient.Lift)
  (nextShape : LinePull (firstShape.path firstAmbient firstLift) base₂₁ context₂₁)
  (nextAmbient : FamilyMap over₂ over₁ context₂₁) (nextLift : nextAmbient.Lift)
  (compositeLift : (nextAmbient.thenFamily firstAmbient).Lift)

/-- Compose two whole-line comparisons using the supplied newest line. -/
def thenLine : LinePull old (base₂₁.thenMap base₁₀) (context₂₁.thenMap context₁₀) where
  line parameter := nextShape.line parameter
  natural := nextShape.natural
  over parameter := (congrArg context₁₀.apply (nextShape.over parameter)).trans
    (firstShape.over (base₂₁.apply parameter))

private theorem path_eq {B : Presheaf} {F : Presheaf} {C : Presheaf} {over : Map F C}
    {first next : PathLine B over}
    (lines : @first.line = @next.line) (endpoints : first.endpoint = next.endpoint) : first = next := by
  cases first
  cases next
  cases lines
  cases endpoints
  rfl

/-- Both ways of transporting the endpoints along the supplied line
give the same actual terms, by injectivity in the composite pullback. -/
theorem then_path :
    (firstShape.thenLine firstAmbient firstLift nextShape).path
        (nextAmbient.thenFamily firstAmbient) compositeLift = nextShape.path nextAmbient nextLift := by
  refine path_eq ?_ ?_
  · rfl
  funext side
  apply Map.equal_of_apply_eq
  intro d parameter
  apply compositeLift.ext
  · exact (((firstShape.thenLine firstAmbient firstLift nextShape).path
      (nextAmbient.thenFamily firstAmbient) compositeLift).endpoint_at side parameter).trans
        ((nextShape.path nextAmbient nextLift).endpoint_at side parameter).symm
  · exact ((firstShape.thenLine firstAmbient firstLift nextShape).endpoint_maps
      (nextAmbient.thenFamily firstAmbient) compositeLift side parameter).trans
        ((congrArg firstAmbient.value.apply (nextShape.endpoint_maps nextAmbient nextLift side parameter)).trans
          (firstShape.endpoint_maps firstAmbient firstLift side (base₂₁.apply parameter))).symm

private theorem map_relabel {direct stepped : PathLine B₂ over₂} (same : direct = stepped)
    (first : FamilyMap direct.displayed.projection old.displayed.projection (base₂₁.thenMap base₁₀))
    (next : FamilyMap stepped.displayed.projection old.displayed.projection (base₂₁.thenMap base₁₀))
    (values : ∀ {d : Nat} (parameter : B₂.At d) (before : direct.Member parameter) (after : stepped.Member parameter),
      before.value = after.value → first.value.apply ⟨parameter, before⟩ = next.value.apply ⟨parameter, after⟩) :
    HEq first next := by
  subst stepped
  exact heq_of_eq (FamilyMap.equal_of_value_eq fun value => values value.1 value.2 value.2 rfl)

/-- Once the transported path records agree, the actual comparison maps
agree on the full moving path for every generalized cube. -/
theorem then_pathMap :
    HEq ((firstShape.thenLine firstAmbient firstLift nextShape).pathMap
        (nextAmbient.thenFamily firstAmbient) compositeLift)
      ((nextShape.pathMap nextAmbient nextLift).thenFamily (firstShape.pathMap firstAmbient firstLift)) := by
  apply map_relabel (firstShape.then_path firstAmbient firstLift nextShape nextAmbient nextLift compositeLift)
  intro d parameter before after same
  exact Sigma.ext rfl (Member.heq_value rfl (congrArg (nextAmbient.value.thenMap firstAmbient.value).apply same))

private theorem lift_relabel {direct stepped : PathLine B₂ over₂} (same : direct = stepped)
    {first : FamilyMap direct.displayed.projection old.displayed.projection (base₂₁.thenMap base₁₀)}
    {next : FamilyMap stepped.displayed.projection old.displayed.projection (base₂₁.thenMap base₁₀)}
    (maps : HEq first next) (before : first.Lift) (after : next.Lift) :
    HEq before after := by
  subst stepped
  cases maps
  exact heq_of_eq (FamilyMap.Lift.proofs_unique before after)

theorem then_pathLift :
    HEq ((firstShape.thenLine firstAmbient firstLift nextShape).pathLift
        (nextAmbient.thenFamily firstAmbient) compositeLift)
      ((nextShape.pathLift nextAmbient nextLift).thenLift (firstShape.pathLift firstAmbient firstLift)) :=
  lift_relabel (firstShape.then_path firstAmbient firstLift nextShape nextAmbient nextLift compositeLift)
    (firstShape.then_pathMap firstAmbient firstLift nextShape nextAmbient nextLift compositeLift) _ _

theorem then_path_fibrant (ambient : Kan Cofibrations.original over₂) :
    ((firstShape.thenLine firstAmbient firstLift nextShape).path
        (nextAmbient.thenFamily firstAmbient) compositeLift).fibrant ambient =
      (nextShape.path nextAmbient nextLift).fibrant ambient :=
  congrArg (fun line : PathLine B₂ over₂ => line.fibrant ambient)
    (firstShape.then_path firstAmbient firstLift nextShape nextAmbient nextLift compositeLift)

/-- For Kan-preserving ambient comparisons, the direct pullback and the
successive pullbacks of the chosen path Kan operation agree over the exact
path record comparison. -/
theorem then_pathLift_liftKan
    {kan₀ : Kan Cofibrations.original over₀} {kan₁ : Kan Cofibrations.original over₁}
    {kan₂ : Kan Cofibrations.original over₂}
    (firstPreserves : firstAmbient.Preserves kan₁ kan₀) (nextPreserves : nextAmbient.Preserves kan₂ kan₁) :
    HEq (((firstShape.thenLine firstAmbient firstLift nextShape).pathLift
        (nextAmbient.thenFamily firstAmbient) compositeLift).liftKan (old.kan kan₀))
      ((nextShape.pathLift nextAmbient nextLift).liftKan
        ((firstShape.pathLift firstAmbient firstLift).liftKan (old.kan kan₀))) := by
  have direct := (firstShape.thenLine firstAmbient firstLift nextShape).path_liftKan
    (nextAmbient.thenFamily firstAmbient) compositeLift
    (FamilyMap.Preserves.thenFamily nextPreserves firstPreserves)
  have first := firstShape.path_liftKan firstAmbient firstLift firstPreserves
  have next := nextShape.path_liftKan nextAmbient nextLift nextPreserves
  have newKan {left right : PathLine B₂ over₂} (same : left = right) : HEq (left.kan kan₂) (right.kan kan₂) := by
    cases same
    rfl
  exact (heq_of_eq direct.symm).trans
    ((newKan (firstShape.then_path firstAmbient firstLift nextShape nextAmbient nextLift compositeLift)).trans
      (heq_of_eq (next.trans (congrArg (nextShape.pathLift nextAmbient nextLift).liftKan first))))

end LinePull

end NatCubical.Glue.Sections.PathLine
