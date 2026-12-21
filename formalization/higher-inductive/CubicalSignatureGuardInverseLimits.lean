import CubicalSignaturePrescribedGuardTowers

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CoherentArityModels.Laws.GuardLifting.AssignmentFamilies.Prescribed.InverseLimits

open BoundSides (CubeSub)
open VertexLabelKernel (Vertex pre vertexSub)
open VertexPresentation (tower towerVertices ZeroLiftable)

universe m

section Limit

variable (stage : Nat → Presheaf.{m}) (step : ∀ n, Map (stage (n + 1)) (stage n))

/-- One actual coherent sequence of cubes, with exact successive
    restrictions in the given signed tower. -/
structure Sequence (d : Nat) where
  entries : ∀ n, (stage n).At d
  links : ∀ n, (step n).apply (entries (n + 1)) = entries n

namespace Sequence

variable {stage step}

theorem ext {d : Nat} {first next : Sequence stage step d}
    (equal : ∀ n, first.entries n = next.entries n) : first = next := by
  cases first
  cases next
  cases funext equal
  rfl

def restrict {d e : Nat} (value : Sequence stage step d) (sub : CubeSub d e) : Sequence stage step e where
  entries n := (stage n).restrict (value.entries n) sub
  links n := ((step n).natural (value.entries (n + 1)) sub).symm.trans
    (congrArg (fun entry => (stage n).restrict entry sub) (value.links n))

end Sequence

/-- The signed inverse limit is computed pointwise, retaining the
    actual stage equations on every cube. -/
def limit : Presheaf.{m} where
  At := Sequence stage step
  restrict := Sequence.restrict
  identity value := Sequence.ext fun n => (stage n).identity (value.entries n)
  compose value first next := Sequence.ext fun n => (stage n).compose (value.entries n) first next
  congruent := by
    intro d e value first next same
    exact Sequence.ext fun n => (stage n).congruent (value.entries n) same

def coordinate (n : Nat) : Map (limit stage step) (stage n) :=
  ⟨fun value => value.entries n,fun _ _ => rfl⟩

theorem coordinate_link {d : Nat} (value : (limit stage step).At d) (n : Nat) :
    (step n).apply ((coordinate stage step (n + 1)).apply value) =
      (coordinate stage step n).apply value :=
  value.links n

theorem finite_projects_to_zero {d : Nat} (value : (limit stage step).At d) :
    ∀ n, (tower stage step n).apply ((coordinate stage step n).apply value) =
      (coordinate stage step 0).apply value
  | 0 => rfl
  | n + 1 =>
      (congrArg (fun q => (tower stage step n).apply q) (value.links n)).trans
        (finite_projects_to_zero value n)

private theorem equalMaps {A B : Presheaf.{m}} {first next : Map A B}
    (agrees : ∀ {d}, ∀ x : A.At d, first.apply x = next.apply x) : first = next := by
  obtain ⟨readFirst, _⟩ := first
  obtain ⟨readNext, _⟩ := next
  have same : @readFirst = @readNext := by
    funext d point
    exact agrees point
  subst readNext
  rfl

/-- A cone into the entire tower consists of the actual signed stage
    maps together with the pointwise compatibility equations. -/
structure Cone (X : Presheaf.{m}) where
  maps : ∀ n, Map X (stage n)
  links : ∀ n {d} (point : X.At d),
    (step n).apply ((maps (n + 1)).apply point) = (maps n).apply point

namespace Cone

variable {stage step} {X : Presheaf.{m}}

def lift (cone : Cone stage step X) : Map X (limit stage step) where
  apply point := ⟨fun n => (cone.maps n).apply point,fun n => cone.links n point⟩
  natural point sub := Sequence.ext fun n => (cone.maps n).natural point sub

theorem lift_coordinates (cone : Cone stage step X) (n : Nat) :
    cone.lift.thenMap (coordinate stage step n) = cone.maps n := rfl

theorem lift_unique (cone : Cone stage step X) (candidate : Map X (limit stage step))
    (agrees : ∀ n, candidate.thenMap (coordinate stage step n) = cone.maps n) :
    candidate = cone.lift := by
  apply equalMaps
  intro d point
  exact Sequence.ext fun n => congrArg (fun map => map.apply point) (agrees n)

end Cone

section Assembly

variable (levels : ∀ n, VertexPresentation (step n))

private abbrev ZeroFaces {d : Nat} (point : (stage 0).At d) :=
  ∀ v : Vertex d,
    {value : (limit stage step).At 0 //
      (coordinate stage step 0).apply value = (stage 0).restrict point (vertexSub v)}

private abbrev StageCube {d : Nat} {point : (stage 0).At d} (faces : ZeroFaces stage step point) (n : Nat) :=
  {value : (stage n).At d //
    ∀ v : Vertex d, (stage n).restrict value (vertexSub v) = (faces v).val.entries n}

private def successor {d : Nat} {point : (stage 0).At d} (faces : ZeroFaces stage step point)
    (n : Nat) (previous : StageCube stage step faces n) (v : Vertex d) :
    {value : (stage (n + 1)).At 0 // (step n).apply value = (stage n).restrict previous.val (vertexSub v)} :=
  ⟨(faces v).val.entries (n + 1),((faces v).val.links n).trans (previous.property v).symm⟩

private def built {d : Nat} (point : (stage 0).At d)
    (faces : ZeroFaces stage step point) : (n : Nat) → StageCube stage step faces n
  | 0 => ⟨point,fun v => (faces v).property.symm⟩
  | n + 1 =>
      let previous := built point faces n
      let inputs := successor stage step faces n previous
      ⟨((levels n).assemble previous.val inputs).val,(levels n).agrees previous.val inputs⟩

private theorem built_link {d : Nat} (point : (stage 0).At d)
    (faces : ZeroFaces stage step point) (n : Nat) :
    (step n).apply (built stage step levels point faces (n + 1)).val =
      (built stage step levels point faces n).val :=
  let previous := built stage step levels point faces n
  ((levels n).assemble previous.val (successor stage step faces n previous)).property

include levels in
private theorem sequence_reflects {d : Nat}
    {first next : Sequence stage step d} (base : first.entries 0 = next.entries 0)
    (faces : ∀ v : Vertex d, first.restrict (vertexSub v) = next.restrict (vertexSub v)) :
    ∀ n, first.entries n = next.entries n
  | 0 => base
  | n + 1 => (levels n).reflects
      ((first.links n).trans ((sequence_reflects base faces n).trans (next.links n).symm))
      (fun v => congrArg (fun cube => cube.entries (n + 1)) (faces v))

/-- Compatible zero sequences assemble to a whole cube, with its
    original finite coordinate at every vertex retained literally. -/
def limitVertices : VertexPresentation (coordinate stage step 0) where
  assemble point faces :=
    ⟨⟨fun n => (built stage step levels point faces n).val,
      built_link stage step levels point faces⟩,rfl⟩
  agrees point faces v := Sequence.ext fun n => (built stage step levels point faces n).property v
  reflects base faces := Sequence.ext (sequence_reflects stage step levels base faces)

/-- Computing the limit cube and then taking a finite coordinate
    agrees literally with assembling that finite truncation alone. -/
theorem finite_assembly_exact {d : Nat} (point : (stage 0).At d)
    (faces : ZeroFaces stage step point) (n : Nat) :
    (coordinate stage step n).apply ((limitVertices stage step levels).assemble point faces).val =
      ((towerVertices stage step levels n).assemble point (fun v =>
        ⟨(coordinate stage step n).apply (faces v).val,
          (finite_projects_to_zero stage step (faces v).val n).trans (faces v).property⟩)).val := by
  let complete := (limitVertices stage step levels).assemble point faces
  let restricted (v : Vertex d) :=
    (⟨(coordinate stage step n).apply (faces v).val,
      (finite_projects_to_zero stage step (faces v).val n).trans (faces v).property⟩ :
      {value : (stage n).At 0 // (tower stage step n).apply value = (stage 0).restrict point (vertexSub v)})
  let short := (towerVertices stage step levels n).assemble point restricted
  apply (towerVertices stage step levels n).reflects
    ((finite_projects_to_zero stage step complete.val n).trans (complete.property.trans short.property.symm))
  intro v
  exact (congrArg (fun cube => (coordinate stage step n).apply cube)
    ((limitVertices stage step levels).agrees point faces v)).trans
      ((towerVertices stage step levels n).agrees point restricted v).symm

include levels in
/-- The exact criterion requires a compatible infinite sequence at
    each original point. Fills reuse whole sequences already on the wall. -/
theorem projection_iff :
    Nonempty (CubeLifting.HasFillers (coordinate stage step 0) Cofibrations.original) ↔
      ∀ point : (stage 0).At 0, Nonempty {values : Sequence stage step 0 // values.entries 0 = point} :=
  (limitVertices stage step levels).original_iff

end Assembly

/-- If every partial sequence can take the next actual step, recursive
    choice builds one coherent zero sequence over each original point. -/
noncomputable def liftZero (available : ∀ n, ZeroLiftable (step n)) (point : (stage 0).At 0) :
    {values : Sequence stage step 0 // values.entries 0 = point} := by
  let advance (n : Nat) (previous : (stage n).At 0) :=
    Classical.choice (available n previous)
  let values := Nat.rec (motive := fun n => (stage n).At 0) point
    (fun n previous => (advance n previous).val)
  exact ⟨⟨values,fun n => (advance n (values n)).property⟩,rfl⟩

end Limit

namespace Counterexample

open VertexLabelKernel (pre_congruent evaluate_subst evaluate)
open DependentVectors.RecursiveCircle (booleanVertexSub)

private abbrev vertexLabels (Label : Type) : Presheaf where
  At d := Vertex d → Label
  restrict points sub v := points (pre sub v)
  identity _ := rfl
  compose points first next := funext fun v => congrArg points
    (funext fun name => (evaluate_subst (first name) next v).symm)
  congruent := by
    intro d e points first next same
    exact funext fun v => congrArg points (pre_congruent same v)

private def relabel {A B : Type} (translate : A → B) : Map (vertexLabels A) (vertexLabels B) :=
  ⟨fun labels v => translate (labels v),fun _ _ => rfl⟩

private abbrev zero : Vertex 0 := Fin.elim0

private theorem at_exact {d : Nat} (v : Vertex d) (point : Vertex 0) :
    pre (vertexSub v) point = v := by
  funext name
  unfold pre
  cases h : v name <;> simp [booleanVertexSub, CubeSub.fromBasic, evaluate, h]

private def relabelVertices {A B : Type} (translate : A → B) :
    VertexPresentation (relabel translate) where
  assemble point faces := ⟨fun v => (faces v).val zero,funext fun v =>
    (congrFun (faces v).property zero).trans (congrArg point (at_exact v zero))⟩
  agrees _ faces v := funext fun probe => by
    change (faces (pre (vertexSub v) probe)).val zero = (faces v).val probe
    rw [at_exact]
    have same : zero = probe := funext fun name => Fin.elim0 name
    exact congrArg (faces v).val same
  reflects {_} {first next} _ faces := funext fun v => by
    have same := congrFun (faces v) zero
    change first (pre (vertexSub v) zero) = next (pre (vertexSub v) zero) at same
    rwa [at_exact] at same

private def Label : Nat → Type
  | 0 => PUnit
  | n + 1 => {chosen : Nat // n ≤ chosen}

private def forget : (n : Nat) → Label (n + 1) → Label n
  | 0, _ => PUnit.unit
  | n + 1, value => ⟨value.val,Nat.le_trans (Nat.le_succ n) value.property⟩

private def stages (n : Nat) : Presheaf := vertexLabels (Label n)

private def steps (n : Nat) : Map (stages (n + 1)) (stages n) :=
  relabel (forget n)

private def presentations (n : Nat) : VertexPresentation (steps n) :=
  relabelVertices (forget n)

private def oneAt : (n : Nat) → Label n
  | 0 => PUnit.unit
  | n + 1 => ⟨n,Nat.le_refl n⟩

private theorem every_prefix_solves (n : Nat) : ZeroLiftable (tower stages steps n) := by
  intro point
  refine ⟨⟨fun _ => oneAt n,?_⟩⟩
  funext vertex
  exact Subsingleton.elim (α := PUnit) _ _

private theorem all_labels_equal (values : Sequence stages steps 0) :
    ∀ n, (values.entries (n + 1) zero).val = (values.entries 1 zero).val
  | 0 => rfl
  | n + 1 => by
      have faces := congrFun (values.links (n + 1)) zero
      have linked : (values.entries (n + 2) zero).val = (values.entries (n + 1) zero).val :=
        congrArg Subtype.val faces
      exact linked.trans (all_labels_equal values n)

/-- Every finite truncation fills over the very same original
    parameter space, but the infinite limit has no zero lift. -/
theorem finite_without_infinite :
    (∀ n, Nonempty (CubeLifting.HasFillers (tower stages steps n) Cofibrations.original)) ∧
      ¬ Nonempty (CubeLifting.HasFillers (coordinate stages steps 0) Cofibrations.original) := by
  refine ⟨fun n => (VertexPresentation.tower_original_iff stages steps presentations n).mpr
    (every_prefix_solves n),?_⟩
  intro fills
  obtain ⟨values,_⟩ := (projection_iff stages steps presentations).mp fills (fun _ => PUnit.unit)
  let bound := (values.entries 1 zero).val
  have tooBig : bound + 1 ≤ (values.entries (bound + 2) zero).val :=
    (values.entries (bound + 2) zero).property
  have equal : (values.entries (bound + 2) zero).val = bound :=
    all_labels_equal values (bound + 1)
  rw [equal] at tooBig
  exact Nat.not_succ_le_self bound tooBig

end Counterexample

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CoherentArityModels.Laws.GuardLifting.AssignmentFamilies.Prescribed.InverseLimits
