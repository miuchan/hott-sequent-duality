import CubicalSignatureGuardAssignmentFamilies

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CoherentArityModels.Laws.GuardLifting.AssignmentFamilies.Prescribed

open BoundSides (CubeSub Dimension)
open CoherentTableSeedComparison (space)
open VertexLabelKernel (Vertex pre vertexSub vertex_square evaluate)
open DependentVectors.RecursiveCircle (booleanVertexSub)
open CubicalMaps (Iso)

universe m

variable {profile : Profile.{m}} (law : Law profile) (model : Algebra profile)

abbrev environments (model : Algebra profile) (Variables : profile.SortName → Type m) : Presheaf.{m} where
  At d := TableEnv model Variables d
  restrict env sub sort name := (space (model.carrier sort)).restrict (env sort name) sub
  identity env := funext fun sort => funext fun name => (space (model.carrier sort)).identity (env sort name)
  compose env first next := funext fun sort => funext fun name =>
    (space (model.carrier sort)).compose (env sort name) first next
  congruent := by
    intro d e env first next same
    exact funext fun sort => funext fun name => (space (model.carrier sort)).congruent (env sort name) same

variable {X : Presheaf.{m}} (change : Map X (componentBase law model))
  {Shared : profile.SortName → Type m} (pick : ∀ sort, Shared sort → law.Variable sort)

/-- The prescribed shared variables form a signed natural full
    environment, already agreeing with the selected component data. -/
structure Data where
  values : Map X (environments model Shared)
  components : ∀ {d : Nat} (point : X.At d) sort (name : Shared sort),
    (values.apply point sort name).1 = (change.apply point).val sort (pick sort name)

variable (data : Data law model change pick)

private def fromShared {d : Nat} (env : TableEnv model law.Variable d) : TableEnv model Shared d :=
  fun sort name => env sort (pick sort name)

/-- A cube of the anchored solution family retains literal equality of
    the complete shared environment, including every prescribed label. -/
abbrev anchored : Presheaf.{m} where
  At d := {point : (familySolutions law model change).At d //
    fromShared law model pick point.2.environment = data.values.apply point.1}
  restrict point sub :=
    ⟨(familySolutions law model change).restrict point.val sub,
      (congrArg (fun env => (environments model Shared).restrict env sub) point.property).trans
        (data.values.natural point.val.1 sub)⟩
  identity point := Subtype.ext ((familySolutions law model change).identity point.val)
  compose point first next := Subtype.ext ((familySolutions law model change).compose point.val first next)
  congruent := by
    intro d e point first next same
    exact Subtype.ext ((familySolutions law model change).congruent point.val same)

def projection : Map (anchored law model change pick data) X :=
  ⟨fun point => point.val.1,fun _ _ => rfl⟩

private theorem anchored_ext {d : Nat} {first next : (anchored law model change pick data).At d}
    (same : first.val.1 = next.val.1) (environments : first.val.2.environment = next.val.2.environment) :
    first = next := by
  apply Subtype.ext
  obtain ⟨⟨p,left⟩,_⟩ := first
  obtain ⟨⟨q,right⟩,_⟩ := next
  change p = q at same
  subst q
  exact congrArg (Sigma.mk p) (CubeSolution.ext environments)

/-- One simultaneous label solution at the indicated vertex, with
    every prescribed shared variable genuinely held fixed. -/
structure VertexSolution {d : Nat} (point : X.At d) (vertex : Vertex d) where
  labels : LabelEnv model law.Variable
  premises : LabelPremises law model (change.apply point).val labels
  shared : ∀ sort (name : Shared sort),
    labels sort (pick sort name) = (data.values.apply point sort name).2 vertex

private theorem vertex_ext {d : Nat} {point : X.At d} {vertex : Vertex d}
    {first next : VertexSolution law model change pick data point vertex}
    (same : first.labels = next.labels) : first = next := by
  cases first
  cases next
  cases same
  rfl

def observe {d : Nat} (point : (anchored law model change pick data).At d) (vertex : Vertex d) :
    VertexSolution law model change pick data point.val.1 vertex where
  labels := labelsAt model point.val.2.environment vertex
  premises :=
    ((solutionsIso law model (change.apply point.val.1).val (change.apply point.val.1).property).forward.apply
      point.val.2 vertex).property
  shared sort name := congrArg (fun env => (env sort name).2 vertex) point.property

/-- A simultaneous solution at each vertex assembles one actual
    guarded cube, with the complete shared environment as prescribed. -/
def assembleCube {d : Nat} (point : X.At d)
    (solves : ∀ vertex : Vertex d, VertexSolution law model change pick data point vertex) :
    (anchored law model change pick data).At d := by
  let env := assemble model (change.apply point).val (fun vertex => (solves vertex).labels)
  have checked : CubePremises law model env :=
    (cube_premises_iff law model env).mpr ⟨(change.apply point).property,fun vertex => (solves vertex).premises⟩
  refine ⟨⟨point,⟨env,rfl,checked⟩⟩,?_⟩
  funext sort name
  exact Prod.ext (data.components point sort name).symm (funext fun vertex => (solves vertex).shared sort name)

theorem observe_assemble {d : Nat} (point : X.At d)
    (solves : ∀ vertex : Vertex d, VertexSolution law model change pick data point vertex) (vertex : Vertex d) :
    observe law model change pick data (assembleCube law model change pick data point solves) vertex = solves vertex := by
  exact vertex_ext law model change pick data rfl

theorem assemble_observe {d : Nat} (point : (anchored law model change pick data).At d) :
    assembleCube law model change pick data point.val.1 (observe law model change pick data point) = point := by
  refine anchored_ext law model change pick data
    (first := assembleCube law model change pick data point.val.1 (observe law model change pick data point))
    (next := point) rfl ?_
  funext sort name
  exact Prod.ext (congrArg (fun comp => comp sort name) point.val.2.assigns.symm) rfl

section Fillers

private abbrev zeroVertex : Vertex 0 := Fin.elim0

private theorem exactVertex {d : Nat} (vertex : Vertex d) : pre (vertexSub vertex) zeroVertex = vertex := by
  funext name
  unfold pre
  cases h : vertex name <;> simp [booleanVertexSub, CubeSub.fromBasic, evaluate, h]

private def movePoint {d : Nat} {first next : X.At d} {vertex : Vertex d}
    (same : first = next) (solves : VertexSolution law model change pick data first vertex) :
    VertexSolution law model change pick data next vertex where
  labels := solves.labels
  premises := Eq.mp (congrArg (fun point =>
    LabelPremises law model (change.apply point).val solves.labels) same) solves.premises
  shared sort name := (solves.shared sort name).trans
    (congrArg (fun point => (data.values.apply point sort name).2 vertex) same)

/-- A solution at the actual zero-face parameter reads back as the
    solution required at that vertex of the generalized parameter. -/
def readVertex {d : Nat} (point : X.At d) (vertex : Vertex d)
    (solves : VertexSolution law model change pick data (X.restrict point (vertexSub vertex)) zeroVertex) :
    VertexSolution law model change pick data point vertex where
  labels := solves.labels
  premises := Eq.mp (congrArg
    (fun matched : Matched law model => LabelPremises law model matched.val solves.labels)
    (change.natural point (vertexSub vertex)).symm) solves.premises
  shared sort name :=
    let compared := congrArg (fun env => (env sort name).2 zeroVertex) (data.values.natural point (vertexSub vertex))
    (solves.shared sort name).trans
      (compared.symm.trans (congrArg (data.values.apply point sort name).2 (exactVertex vertex)))

/-- Only actual vertex parameters require simultaneous solutions,
    including the exact labels on the prescribed shared variables. -/
def VertexSolvable : Prop :=
  ∀ point : X.At 0, Nonempty (VertexSolution law model change pick data point zeroVertex)

private def fromWall {d : Nat} (point : X.At d) {extent : Extent d}
    (wall : Partial (anchored law model change pick data) extent)
    (over : CubeLifting.OnCube (projection law model change pick data) point wall)
    (vertex : Vertex d) (visible : extent.holds (vertexSub vertex)) :
    VertexSolution law model change pick data point vertex :=
  let cube := wall.value (vertexSub vertex) visible
  readVertex law model change pick data point vertex
    (movePoint law model change pick data (over (vertexSub vertex) visible)
      (observe law model change pick data cube zeroVertex))

private noncomputable def selectSolution {d : Nat} (available : VertexSolvable law model change pick data)
    (point : X.At d) {extent : Extent d} (wall : Partial (anchored law model change pick data) extent)
    (over : CubeLifting.OnCube (projection law model change pick data) point wall)
    (vertex : Vertex d) : VertexSolution law model change pick data point vertex := by
  classical
  exact if visible : extent.holds (vertexSub vertex) then fromWall law model change pick data point wall over vertex visible
    else readVertex law model change pick data point vertex (Classical.choice (available (X.restrict point (vertexSub vertex))))

private theorem sampled {d e : Nat} (available : VertexSolvable law model change pick data)
    (point : X.At d) {extent : Extent d} (wall : Partial (anchored law model change pick data) extent)
    (over : CubeLifting.OnCube (projection law model change pick data) point wall)
    (sub : CubeSub d e) (visible : extent.holds sub) (vertex : Vertex e) sort (name : law.Variable sort) :
    (selectSolution law model change pick data available point wall over (pre sub vertex)).labels sort name =
      ((wall.value sub visible).val.2.environment sort name).2 vertex := by
  let q := vertexSub vertex
  let r := vertexSub (pre sub vertex)
  have along := extent.stable visible q
  have readSub : CubeEquivalent (sub.thenDo q) r := vertex_square sub vertex
  have marked : extent.holds r := (extent.congruent readSub).mp along
  classical
  unfold selectSolution
  rw [dite_eq_left marked]
  let read (cube : (anchored law model change pick data).At 0) :=
    (cube.val.2.environment sort name).2 zeroVertex
  have onVert := congrArg read (wall.natural sub q visible along)
  have sameVertex := congrArg read (wall.congruent readSub along marked)
  exact sameVertex.symm.trans (onVert.symm.trans
    (congrArg ((wall.value sub visible).val.2.environment sort name).2 (exactVertex vertex)))

/-- Fill an arbitrary permitted relative face. At visible vertices
    the actual boundary is reused, including all its shared labels. -/
noncomputable def fillers (cof : Cofibrations) (available : VertexSolvable law model change pick data) :
    CubeLifting.HasFillers (projection law model change pick data) cof := by
  intro d extent allowed point wall over
  let solved := selectSolution law model change pick data available point wall over
  let filled := assembleCube law model change pick data point solved
  refine ⟨filled,rfl,?_⟩
  intro e sub visible
  apply anchored_ext law model change pick data (over sub visible).symm
  funext sort name
  apply Prod.ext
  · let incoming := wall.value sub visible
    have onTarget : (change.apply incoming.val.1).val sort name = (change.apply point).val sort name :=
      (congrArg (fun x => (change.apply (d := e) x).val sort name) (over sub visible)).trans
        (congrArg (fun x => x.val sort name) (change.natural point sub).symm)
    exact onTarget.symm.trans (congrArg (fun assignment => assignment sort name) incoming.val.2.assigns).symm
  · exact funext fun vertex => sampled law model change pick data available point wall over sub visible vertex sort name

private theorem noBottom {d e : Nat} (probe : CubeSub d e) (seen : (Extent.formula (.bottom : Dimension d)).holds probe) : False :=
  Bool.noConfusion ((Extent.formula_holds (.bottom : Dimension d) probe).mp seen)

private def emptyWall (d : Nat) : Partial (anchored law model change pick data) (Extent.formula (.bottom : Dimension d)) where
  value probe seen := (noBottom probe seen).elim
  natural probe _ seen _ := (noBottom probe seen).elim
  congruent {_e} {probe} {_next} _ seen _ := (noBottom probe seen).elim

/-- Exact criterion for lifts of the prescribed family. The
    finite-dimensional boundary adds no new equations at vertices
    beyond the prescribed simultaneous system. -/
theorem projection_iff :
    Nonempty (CubeLifting.HasFillers (projection law model change pick data) Cofibrations.original) ↔
      VertexSolvable law model change pick data := by
  constructor
  · rintro ⟨certified⟩ point
    let chosen := certified (Extent.formula (.bottom : Dimension 0)) ⟨.bottom,rfl⟩ point
      (emptyWall law model change pick data 0) (fun probe seen => (noBottom probe seen).elim)
    exact ⟨movePoint law model change pick data chosen.over
      (observe law model change pick data chosen.value zeroVertex)⟩
  · intro available
    exact ⟨fillers law model change pick data Cofibrations.original available⟩

end Fillers

section BaseChange

variable {Y : Presheaf.{m}} (along : Map Y X)

/-- The prescribed complete environment and the components are both
    reindexed along the same actual signed map. -/
def pullData : Data law model (along.thenMap change) pick where
  values := along.thenMap data.values
  components point sort name := data.components (along.apply point) sort name

set_option hygiene false in
local notation "Original" => anchored law model change pick data
set_option hygiene false in
local notation "Pulled" => anchored law model (along.thenMap change) pick (pullData law model change pick data along)
set_option hygiene false in
local notation "Cartesian" => (projection law model change pick data).pullback along

private def store {d : Nat} (point : (Pulled).At d) : (Cartesian).At d :=
  ⟨(point.val.1,⟨⟨along.apply point.val.1,point.val.2⟩,point.property⟩),rfl⟩

private def recover {d : Nat} (point : (Cartesian).At d) : (Pulled).At d :=
  let old := point.val.2
  let assembled : CubeSolution law model (change.apply (along.apply point.val.1)).val d :=
    ⟨old.val.2.environment,old.val.2.assigns.trans (congrArg (fun x => (change.apply x).val) point.property),
      old.val.2.checked⟩
  ⟨⟨point.val.1,assembled⟩,old.property.trans (congrArg data.values.apply point.property)⟩

/-- Actual signed natural isomorphism over the arbitrary new
    parameter. Neither leg relabels any variable. -/
def pullIso : Iso Pulled Cartesian where
  forward := ⟨store law model change pick data along,fun point sub =>
    Subtype.ext (Prod.ext rfl (anchored_ext law model change pick data (along.natural point.val.1 sub) rfl))⟩
  backward := ⟨recover law model change pick data along,fun _ _ =>
    anchored_ext law model (along.thenMap change) pick (pullData law model change pick data along) rfl rfl⟩
  backward_forward _ :=
    anchored_ext law model (along.thenMap change) pick (pullData law model change pick data along) rfl rfl
  forward_backward point := Subtype.ext
    (Prod.ext rfl (anchored_ext law model change pick data point.property.symm rfl))

theorem pull_projection_exact :
    (pullIso law model change pick data along).forward.thenMap
      ((projection law model change pick data).pullbackProjection along) =
    projection law model (along.thenMap change) pick (pullData law model change pick data along) :=
  rfl

/-- Relative lifting is pulled back along any parameter map; the
    inherited boundary is the original strict shared environment. -/
noncomputable def pullFillers (cof : Cofibrations)
    (lifts : CubeLifting.HasFillers (projection law model change pick data) cof) :
    CubeLifting.HasFillers
      (projection law model (along.thenMap change) pick (pullData law model change pick data along)) cof := by
  intro d extent allowed parameter wall square
  let iso := pullIso law model change pick data along
  let original : CubeLifting.HasFillers ((projection law model change pick data).pullbackProjection along) cof :=
    CubeLifting.pullback lifts along
  let transported := CubeLifting.mapPartial iso.forward wall
  let chosen := original extent allowed parameter transported square
  refine ⟨iso.backward.apply chosen.value,chosen.over,?_⟩
  intro e sub visible
  exact (iso.backward.natural chosen.value sub).trans
    ((congrArg iso.backward.apply (chosen.agrees sub visible)).trans
      (iso.backward_forward (wall.value sub visible)))

/-- Even when the original projection fails elsewhere, reindexing
    only needs solutions over the prescribed parameters it reaches. -/
theorem pull_projection_iff :
    Nonempty (CubeLifting.HasFillers
      (projection law model (along.thenMap change) pick (pullData law model change pick data along))
      Cofibrations.original) ↔
      ∀ point : Y.At 0, Nonempty (VertexSolution law model change pick data (along.apply point) zeroVertex) := by
  rw [projection_iff]
  constructor
  · intro lift point
    obtain ⟨actual⟩ := lift point
    exact ⟨⟨actual.labels,actual.premises,actual.shared⟩⟩
  · intro lift point
    obtain ⟨actual⟩ := lift point
    exact ⟨⟨actual.labels,actual.premises,actual.shared⟩⟩

end BaseChange

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CoherentArityModels.Laws.GuardLifting.AssignmentFamilies.Prescribed
