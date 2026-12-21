import CubicalSignaturePrescribedGuardLifting

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CoherentArityModels.Laws.GuardLifting.AssignmentFamilies.Prescribed

open BoundSides (CubeSub Dimension)
open VertexLabelKernel (Vertex pre vertexSub vertex_square evaluate)
open DependentVectors.RecursiveCircle (booleanVertexSub)

universe m

/-- A strict cube over a fixed base is reconstructed from its
    actual signed zero faces, with those faces retained literally. -/
structure VertexPresentation {E X : Presheaf.{m}} (p : Map E X) where
  assemble : ∀ {d} (point : X.At d),
    (∀ v : Vertex d, {value : E.At 0 // p.apply value = X.restrict point (vertexSub v)}) →
    {value : E.At d // p.apply value = point}
  agrees : ∀ {d} (point : X.At d)
    (faces : ∀ v : Vertex d, {value : E.At 0 // p.apply value = X.restrict point (vertexSub v)})
    (v : Vertex d), E.restrict (assemble point faces).val (vertexSub v) = (faces v).val
  reflects : ∀ {d} {first next : E.At d}, p.apply first = p.apply next →
    (∀ v : Vertex d, E.restrict first (vertexSub v) = E.restrict next (vertexSub v)) →
    first = next

namespace VertexPresentation

variable {E B X : Presheaf.{m}} {p : Map B X} {q : Map E B}

private def projected {d : Nat} (point : X.At d)
    (faces : ∀ v : Vertex d, {value : E.At 0 // (q.thenMap p).apply value = X.restrict point (vertexSub v)})
    (v : Vertex d) : {value : B.At 0 // p.apply value = X.restrict point (vertexSub v)} :=
  ⟨q.apply (faces v).val,(faces v).property⟩

private def lifted (first : VertexPresentation p) {d : Nat} (point : X.At d)
    (faces : ∀ v : Vertex d, {value : E.At 0 // (q.thenMap p).apply value = X.restrict point (vertexSub v)})
    (v : Vertex d) :
    {value : E.At 0 // q.apply value = B.restrict (first.assemble point (projected point faces)).val (vertexSub v)} :=
  ⟨(faces v).val,(first.agrees point (projected point faces) v).symm⟩

/-- Sequential assembly of dependent zero lifts. The second
    assembly occurs over the very cube produced by the first. -/
def compose (first : VertexPresentation p) (next : VertexPresentation q) :
    VertexPresentation (q.thenMap p) where
  assemble point faces :=
    let middle := first.assemble point (projected point faces)
    let result := next.assemble middle.val (lifted first point faces)
    ⟨result.val,(congrArg p.apply result.property).trans middle.property⟩
  agrees point faces v :=
    next.agrees (first.assemble point (projected point faces)).val (lifted first point faces) v
  reflects {d} {a b} same faces := by
    apply next.reflects (first.reflects same ?_) faces
    intro v
    exact (q.natural a (vertexSub v)).trans
      ((congrArg (q.apply (d := 0)) (faces v)).trans (q.natural b (vertexSub v)).symm)

section Fibres

variable {A : Presheaf.{m}} {over : Map A X}

def observeFaces {d : Nat} (point : X.At d) (value : { cube : A.At d // over.apply cube = point})
    (v : Vertex d) : { cube : A.At 0 // over.apply cube = X.restrict point (vertexSub v)} :=
  ⟨A.restrict value.val (vertexSub v),(over.natural value.val (vertexSub v)).symm.trans
    (congrArg (fun base => X.restrict base (vertexSub v)) value.property)⟩

theorem observe_assemble_faces (vertices : VertexPresentation over) {d : Nat} (point : X.At d)
    (faces : ∀ v : Vertex d, {cube : A.At 0 // over.apply cube = X.restrict point (vertexSub v)}) :
    observeFaces point (vertices.assemble point faces) = faces :=
  funext fun v => Subtype.ext (vertices.agrees point faces v)

theorem assemble_observed_faces (vertices : VertexPresentation over) {d : Nat} (point : X.At d)
    (value : {cube : A.At d // over.apply cube = point}) :
    vertices.assemble point (observeFaces point value) = value :=
  Subtype.ext (vertices.reflects ((vertices.assemble point (observeFaces point value)).property.trans value.property.symm)
    (vertices.agrees point (observeFaces point value)))

end Fibres

private abbrev zero : Vertex 0 := Fin.elim0

private theorem exactVertex {d : Nat} (v : Vertex d) : pre (vertexSub v) zero = v := by
  funext name
  unfold pre
  cases h : v name <;> simp [booleanVertexSub, CubeSub.fromBasic, evaluate, h]

private theorem noBottom {d e : Nat} (probe : CubeSub d e) (seen : (Extent.formula (.bottom : Dimension d)).holds probe) : False :=
  Bool.noConfusion ((Extent.formula_holds (.bottom : Dimension d) probe).mp seen)

private def emptyWall (E : Presheaf.{m}) (d : Nat) : Partial E (Extent.formula (.bottom : Dimension d)) where
  value probe seen := (noBottom probe seen).elim
  natural probe _ seen _ := (noBottom probe seen).elim
  congruent {_e} {probe} {_next} _ seen _ := (noBottom probe seen).elim

variable {A : Presheaf.{m}} {over : Map A X}

/-- Compatible zero-dimensional lifts over the original parameter. -/
def ZeroLiftable (over : Map A X) : Prop :=
  ∀ point : X.At 0, Nonempty {value : A.At 0 // over.apply value = point}

private noncomputable def chooseFace {d : Nat} (available : ZeroLiftable over)
    (point : X.At d) {extent : Extent d} (wall : Partial A extent)
    (exact : CubeLifting.OnCube over point wall) (v : Vertex d) :
    {value : A.At 0 // over.apply value = X.restrict point (vertexSub v)} := by
  classical
  exact if visible : extent.holds (vertexSub v) then ⟨wall.value (vertexSub v) visible,exact _ visible⟩
    else Classical.choice (available (X.restrict point (vertexSub v)))

/-- For every permitted face formula, fill all hidden zero faces
    while retaining the actual complete upper-level boundary. -/
noncomputable def fillers (vertices : VertexPresentation over) (cof : Cofibrations)
    (available : ZeroLiftable over) : CubeLifting.HasFillers over cof := by
  intro d extent allowed point wall exact
  let faces := chooseFace available point wall exact
  let chosen := vertices.assemble point faces
  refine ⟨chosen.val,chosen.property,?_⟩
  intro e sub visible
  apply vertices.reflects ((over.natural chosen.val sub).symm.trans
    ((congrArg (fun key : X.At d => X.restrict key sub) chosen.property).trans (exact sub visible).symm))
  intro v
  let probe := vertexSub v
  let next := vertexSub (pre sub v)
  have there := extent.stable visible probe
  have same := vertex_square sub v
  have visibleNext : extent.holds next := (extent.congruent same).mp there
  have faceExact : (faces (pre sub v)).val = wall.value next visibleNext := by
    classical
    unfold faces chooseFace
    rw [dite_eq_left visibleNext]
  exact (A.compose chosen.val sub probe).trans
    ((A.congruent chosen.val same).trans
      ((vertices.agrees point faces _).trans
        (faceExact.trans ((wall.congruent same there visibleNext).symm.trans
          (wall.natural sub probe visible there).symm))))

theorem original_iff (vertices : VertexPresentation over) :
    Nonempty (CubeLifting.HasFillers over Cofibrations.original) ↔ ZeroLiftable over := by
  constructor
  · rintro ⟨filled⟩ point
    let chosen := filled (Extent.formula (.bottom : Dimension 0)) ⟨.bottom,rfl⟩ point
      (emptyWall A 0) (fun probe seen => (noBottom probe seen).elim)
    exact ⟨⟨chosen.value,chosen.over⟩⟩
  · intro lifts
    exact ⟨vertices.fillers Cofibrations.original lifts⟩

/-- The identity has no independent choices of vertex lifts. -/
def identity (X : Presheaf.{m}) : VertexPresentation (Map.identityMap X) where
  assemble point _ := ⟨point,rfl⟩
  agrees _ faces v := (faces v).property.symm
  reflects same _ := same

section Towers

variable (stage : Nat → Presheaf.{m}) (step : ∀ n, Map (stage (n + 1)) (stage n))

/-- The actual composite down an arbitrary finite prefix of an
    indexed tower. Every step may depend on the preceding solution. -/
def tower : (n : Nat) → Map (stage n) (stage 0)
  | 0 => Map.identityMap _
  | n + 1 => (step n).thenMap (tower n)

def towerVertices (levels : ∀ n, VertexPresentation (step n)) :
    (n : Nat) → VertexPresentation (tower stage step n)
  | 0 => VertexPresentation.identity _
  | n + 1 => (towerVertices levels n).compose (levels n)

theorem tower_original_iff (levels : ∀ n, VertexPresentation (step n)) (n : Nat) :
    Nonempty (CubeLifting.HasFillers (tower stage step n) Cofibrations.original) ↔
      ZeroLiftable (tower stage step n) :=
  (towerVertices stage step levels n).original_iff

end Towers

theorem composite_zero_iff :
    ZeroLiftable (q.thenMap p) ↔
      ∀ point : X.At 0, ∃ middle : B.At 0, p.apply middle = point ∧
        Nonempty {upper : E.At 0 // q.apply upper = middle} := by
  constructor
  · intro lifts point
    obtain ⟨upper, exact⟩ := lifts point
    exact ⟨q.apply upper,exact,⟨⟨upper,rfl⟩⟩⟩
  · intro lifts point
    obtain ⟨middle, middleOver, ⟨upper, upperOver⟩⟩ := lifts point
    exact ⟨⟨upper,(congrArg p.apply upperOver).trans middleOver⟩⟩

end VertexPresentation

section Anchored

variable {profile : Profile.{m}} (law : Law profile) (model : Algebra profile)
  {X : Presheaf.{m}} (change : Map X (componentBase law model))
  {Shared : profile.SortName → Type m} (pick : ∀ sort, Shared sort → law.Variable sort)
  (data : Data law model change pick)

set_option hygiene false in
local notation "Guards" => anchored law model change pick data

set_option hygiene false in
local notation "Project" => projection law model change pick data

private theorem guards_ext {d : Nat} {first next : (Guards).At d}
    (base : (Project).apply first = (Project).apply next)
    (values : first.val.2.environment = next.val.2.environment) : first = next := by
  apply Subtype.ext
  obtain ⟨⟨first,source⟩,_⟩ := first
  obtain ⟨⟨next,target⟩,_⟩ := next
  change first = next at base
  subst next
  exact congrArg (Sigma.mk first) (CubeSolution.ext values)

private def moveObservation {first next : X.At 0} (same : first = next)
    (solution : VertexSolution law model change pick data first VertexPresentation.zero) :
    VertexSolution law model change pick data next VertexPresentation.zero where
  labels := solution.labels
  premises := same ▸ solution.premises
  shared := same ▸ solution.shared

private def atVertex {d : Nat} (point : X.At d) (v : Vertex d)
    (face : {value : (Guards).At 0 // (Project).apply value = X.restrict point (vertexSub v)}) :
    VertexSolution law model change pick data point v :=
  readVertex law model change pick data point v
    (moveObservation law model change pick data face.property
      (observe law model change pick data face.val VertexPresentation.zero))

private theorem read_atVertex {d : Nat} (point : X.At d) (v : Vertex d)
    (face : {value : (Guards).At 0 // (Project).apply value = X.restrict point (vertexSub v)})
    (sort : profile.SortName) (name : law.Variable sort) :
    (atVertex law model change pick data point v face).labels sort name =
      (face.val.val.2.environment sort name).2 VertexPresentation.zero :=
  rfl

private theorem components_eq {d : Nat} {first next : (Guards).At d}
    (same : (Project).apply first = (Project).apply next)
    (sort : profile.SortName) (name : law.Variable sort) :
    (first.val.2.environment sort name).1 = (next.val.2.environment sort name).1 :=
  (congrArg (fun component => component sort name) first.val.2.assigns).trans
    ((congrArg (fun parameter : X.At d => (change.apply parameter).val sort name) same).trans
      (congrArg (fun component => component sort name) next.val.2.assigns).symm)

/-- The anchored guard family is strictly determined by the actual
    vertex lifts above its base, including their prescribed labels. -/
def anchoredVertices : VertexPresentation Project where
  assemble point faces :=
    ⟨assembleCube law model change pick data point (fun v => atVertex law model change pick data point v (faces v)),rfl⟩
  agrees point faces v := by
    let first := (Guards).restrict
      (assembleCube law model change pick data point (fun v => atVertex law model change pick data point v (faces v)))
      (vertexSub v)
    let next := (faces v).val
    have base : (Project).apply first = (Project).apply next := (faces v).property.symm
    apply guards_ext law model change pick data base
    funext sort name
    apply Prod.ext (components_eq law model change pick data base sort name)
    funext vertex
    have h : vertex = VertexPresentation.zero := funext fun name => Fin.elim0 name
    subst vertex
    change (atVertex law model change pick data point (pre (vertexSub v) VertexPresentation.zero)
      (faces (pre (vertexSub v) VertexPresentation.zero))).labels sort name =
      (next.val.2.environment sort name).2 VertexPresentation.zero
    rw [VertexPresentation.exactVertex v]
    exact read_atVertex law model change pick data point v (faces v) sort name
  reflects same faces := by
    apply guards_ext law model change pick data same
    funext sort name
    apply Prod.ext (components_eq law model change pick data same sort name)
    funext v
    have h := congrArg (fun cube : (Guards).At 0 =>
      (cube.val.2.environment sort name).2 VertexPresentation.zero) (faces v)
    change (_ : Vertex _ → _) (pre (vertexSub v) VertexPresentation.zero) =
      (_ : Vertex _ → _) (pre (vertexSub v) VertexPresentation.zero) at h
    simpa only [VertexPresentation.exactVertex v] using h

end Anchored

section Paired

variable {profile upperProfile : Profile.{m}}
  (law : Law profile) (model : Algebra profile)
  {X : Presheaf.{m}} (change : Map X (componentBase law model))
  {Shared : profile.SortName → Type m} (pick : ∀ sort, Shared sort → law.Variable sort)
  (data : Data law model change pick)
  (upperLaw : Law upperProfile) (upperModel : Algebra upperProfile)
  (next : Map (anchored law model change pick data) (componentBase upperLaw upperModel))
  {UpperShared : upperProfile.SortName → Type m}
  (upperPick : ∀ sort, UpperShared sort → upperLaw.Variable sort)
  (upperData : Data upperLaw upperModel next upperPick)

set_option hygiene false in
local notation "LowerGuards" => anchored law model change pick data

set_option hygiene false in
local notation "LowerMap" => projection law model change pick data

set_option hygiene false in
local notation "UpperMap" => projection upperLaw upperModel next upperPick upperData

/-- The second guard policy sees the actual first solution cube.
    No independent liftability for either stage is required. -/
def pairedVertices : VertexPresentation ((UpperMap).thenMap (LowerMap)) :=
  (anchoredVertices law model change pick data).compose
    (anchoredVertices upperLaw upperModel next upperPick upperData)

theorem paired_projection_iff :
    Nonempty (CubeLifting.HasFillers ((UpperMap).thenMap (LowerMap)) Cofibrations.original) ↔
      ∀ point : X.At 0, ∃ lower : (LowerGuards).At 0, (LowerMap).apply lower = point ∧
        Nonempty {upper : (anchored upperLaw upperModel next upperPick upperData).At 0 //
          (UpperMap).apply upper = lower} :=
  (pairedVertices law model change pick data upperLaw upperModel next upperPick upperData).original_iff.trans
    VertexPresentation.composite_zero_iff

end Paired

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CoherentArityModels.Laws.GuardLifting.AssignmentFamilies.Prescribed
