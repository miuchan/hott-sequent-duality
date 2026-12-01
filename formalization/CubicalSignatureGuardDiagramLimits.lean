import CubicalSignaturePrescribedGuardTowers

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CoherentArityModels.Laws.GuardLifting.AssignmentFamilies.Prescribed.DiagramLimits

open BoundSides (CubeSub)
open VertexLabelKernel (Vertex vertexSub)

universe m

/-- A small diagram of signed cubical maps over a fixed parameter.
    Compatibility is imposed for each given arrow, including parallel arrows. -/
structure Diagram (X : Presheaf.{m}) (I : Type m) where
  stage : I → Presheaf.{m}
  projection : ∀ i, Map (stage i) X
  Arrow : I → I → Type m
  transition : ∀ {i j}, Arrow i j → Map (stage j) (stage i)
  over : ∀ {i j} (arrow : Arrow i j) {d} (value : (stage j).At d),
    (projection i).apply ((transition arrow).apply value) = (projection j).apply value

namespace Diagram

variable {X : Presheaf.{m}} {I : Type m} (diagram : Diagram X I)

/-- The entire compatible tuple above one literal base cube.
    The base is retained even when the diagram is empty. -/
structure Tuple (d : Nat) where
  parameter : X.At d
  entries : ∀ i, (diagram.stage i).At d
  over : ∀ i, (diagram.projection i).apply (entries i) = parameter
  links : ∀ {i j} (arrow : diagram.Arrow i j), (diagram.transition arrow).apply (entries j) = entries i

namespace Tuple

variable {diagram}

theorem ext {d : Nat} {first next : diagram.Tuple d}
    (base : first.parameter = next.parameter)
    (coordinates : ∀ i, first.entries i = next.entries i) : first = next := by
  obtain ⟨a,readFirst,_,_⟩ := first
  obtain ⟨b,readNext,_,_⟩ := next
  change a = b at base
  subst b
  have equal : readFirst = readNext := funext coordinates
  subst readNext
  rfl

def restrict {d e : Nat} (value : diagram.Tuple d) (sub : CubeSub d e) : diagram.Tuple e where
  parameter := X.restrict value.parameter sub
  entries i := (diagram.stage i).restrict (value.entries i) sub
  over i := ((diagram.projection i).natural (value.entries i) sub).symm.trans
    (congrArg (fun base => X.restrict base sub) (value.over i))
  links arrow := ((diagram.transition arrow).natural (value.entries _) sub).symm.trans
    (congrArg (fun entry => (diagram.stage _).restrict entry sub) (value.links arrow))

end Tuple

def limit : Presheaf.{m} where
  At := diagram.Tuple
  restrict := Tuple.restrict
  identity value := Tuple.ext (X.identity value.parameter) (fun i => (diagram.stage i).identity (value.entries i))
  compose value first next := Tuple.ext (X.compose value.parameter first next)
    (fun i => (diagram.stage i).compose (value.entries i) first next)
  congruent := by
    intro d e value first next same
    exact Tuple.ext (X.congruent value.parameter same)
      (fun i => (diagram.stage i).congruent (value.entries i) same)

def limitProjection : Map diagram.limit X :=
  ⟨Tuple.parameter, fun _ _ => rfl⟩

def coordinate (i : I) : Map diagram.limit (diagram.stage i) :=
  ⟨fun item => item.entries i, fun _ _ => rfl⟩

private theorem map_ext {A B : Presheaf.{m}} {first next : Map A B}
    (equal : ∀ {d} (value : A.At d), first.apply value = next.apply value) : first = next := by
  obtain ⟨readFirst,_⟩ := first
  obtain ⟨readNext,_⟩ := next
  have same : @readFirst = @readNext := by
    funext d value
    exact equal value
  subst readNext
  rfl

theorem coordinate_over (i : I) :
    (diagram.coordinate i).thenMap (diagram.projection i) = diagram.limitProjection :=
  map_ext (fun value => value.over i)

theorem coordinate_link {i j : I} (arrow : diagram.Arrow i j) :
    (diagram.coordinate j).thenMap (diagram.transition arrow) = diagram.coordinate i :=
  map_ext (fun value => value.links arrow)

/-- Strict cones in the slice, with the prescribed map to the common base. -/
structure Cone {Y : Presheaf.{m}} (over : Map Y X) where
  maps : ∀ i, Map Y (diagram.stage i)
  parameter : ∀ i {d} (value : Y.At d),
    (diagram.projection i).apply ((maps i).apply value) = over.apply value
  coherence : ∀ {i j} (arrow : diagram.Arrow i j) {d} (value : Y.At d),
    (diagram.transition arrow).apply ((maps j).apply value) = (maps i).apply value

namespace Cone

variable {diagram} {Y : Presheaf.{m}} {over : Map Y X}

def lift (cone : diagram.Cone over) : Map Y diagram.limit where
  apply value := ⟨over.apply value,fun i => (cone.maps i).apply value,fun i => cone.parameter i value,
    fun arrow => cone.coherence arrow value⟩
  natural value sub := Tuple.ext (over.natural value sub) (fun i => (cone.maps i).natural value sub)

theorem lift_over (cone : diagram.Cone over) :
    cone.lift.thenMap diagram.limitProjection = over := rfl

theorem lift_coordinate (cone : diagram.Cone over) (i : I) :
    cone.lift.thenMap (diagram.coordinate i) = cone.maps i := rfl

theorem lift_unique (cone : diagram.Cone over) (candidate : Map Y diagram.limit)
    (onBase : candidate.thenMap diagram.limitProjection = over)
    (onStages : ∀ i, candidate.thenMap (diagram.coordinate i) = cone.maps i) :
    candidate = cone.lift := by
  apply map_ext
  intro d value
  exact Tuple.ext (congrArg (fun map => map.apply value) onBase)
    (fun i => congrArg (fun map => map.apply value) (onStages i))

end Cone

section Assembly

variable (presentations : ∀ i, VertexPresentation (diagram.projection i))

abbrev FaceData {d : Nat} (point : X.At d) :=
  ∀ v : Vertex d, {value : diagram.limit.At 0 // diagram.limitProjection.apply value = X.restrict point (vertexSub v)}

def coordinateFaces {d : Nat} {point : X.At d} (faces : diagram.FaceData point) (i : I) (v : Vertex d) :
    {value : (diagram.stage i).At 0 // (diagram.projection i).apply value = X.restrict point (vertexSub v)} :=
  ⟨(faces v).val.entries i,((faces v).val.over i).trans (faces v).property⟩

private def assembleAt {d : Nat} (point : X.At d)
    (faces : diagram.FaceData point) (i : I) :
    {value : (diagram.stage i).At d // (diagram.projection i).apply value = point} :=
  (presentations i).assemble point (diagram.coordinateFaces faces i)

private theorem assembled_link {d : Nat} (point : X.At d) (faces : diagram.FaceData point)
    {i j : I} (arrow : diagram.Arrow i j) :
    (diagram.transition arrow).apply (diagram.assembleAt presentations point faces j).val =
      (diagram.assembleAt presentations point faces i).val := by
  let prior := diagram.assembleAt presentations point faces i
  let latter := diagram.assembleAt presentations point faces j
  apply (presentations i).reflects
    ((diagram.over arrow latter.val).trans (latter.property.trans prior.property.symm))
  intro vertex
  exact ((diagram.transition arrow).natural latter.val (vertexSub vertex)).trans
    ((congrArg (diagram.transition arrow).apply
      ((presentations j).agrees point (diagram.coordinateFaces faces j) vertex)).trans
        (((faces vertex).val.links arrow).trans
          ((presentations i).agrees point (diagram.coordinateFaces faces i) vertex).symm))

/-- The entire limit is vertex-presented. Each coherent incoming
    tuple remains intact on its designated signed zero face. -/
def limitVertices : VertexPresentation diagram.limitProjection where
  assemble point faces := ⟨⟨point,fun i => (diagram.assembleAt presentations point faces i).val,
    fun i => (diagram.assembleAt presentations point faces i).property,
    fun arrow => diagram.assembled_link presentations point faces arrow⟩,rfl⟩
  agrees point faces vertex := Tuple.ext (faces vertex).property.symm
    (fun i => (presentations i).agrees point (diagram.coordinateFaces faces i) vertex)
  reflects {_} {first next} equal faces := Tuple.ext equal (fun i =>
    (presentations i).reflects ((first.over i).trans (equal.trans (next.over i).symm))
      (fun vertex => congrArg (fun cube => cube.entries i) (faces vertex)))

theorem coordinate_assembly {d : Nat} (point : X.At d) (faces : diagram.FaceData point) (i : I) :
    (diagram.coordinate i).apply ((diagram.limitVertices presentations).assemble point faces).val =
      ((presentations i).assemble point (diagram.coordinateFaces faces i)).val :=
  rfl

include presentations in
/-- Exact original CCHM criterion for an arbitrary small diagram.
    At visible vertices the filler retains the whole actual cone. -/
theorem fillers_iff :
    Nonempty (CubeLifting.HasFillers diagram.limitProjection Cofibrations.original) ↔
      ∀ point : X.At 0, Nonempty {values : diagram.Tuple 0 // values.parameter = point} :=
  (diagram.limitVertices presentations).original_iff

end Assembly

section Reindex

variable {J : Type m} (select : J → I)

/-- Restriction along any selection of objects, including arbitrary
    ordinal subdiagrams and finite collections of coordinates. -/
def reindex : Diagram X J where
  stage j := diagram.stage (select j)
  projection j := diagram.projection (select j)
  Arrow i j := diagram.Arrow (select i) (select j)
  transition := diagram.transition
  over := diagram.over

def reindexLimit : Map diagram.limit (diagram.reindex select).limit where
  apply value := ⟨value.parameter,fun j => value.entries (select j),
    fun j => value.over (select j), value.links⟩
  natural _ _ := Tuple.ext rfl (fun _ => rfl)

theorem reindex_over :
    (diagram.reindexLimit select).thenMap (diagram.reindex select).limitProjection = diagram.limitProjection :=
  rfl

theorem reindex_assembly (presentations : ∀ i, VertexPresentation (diagram.projection i))
    {d : Nat} (point : X.At d) (faces : diagram.FaceData point) :
    (diagram.reindexLimit select).apply ((diagram.limitVertices presentations).assemble point faces).val =
      (((diagram.reindex select).limitVertices (fun j => presentations (select j))).assemble point
        (fun v => ⟨(diagram.reindexLimit select).apply (faces v).val,(faces v).property⟩)).val :=
  Tuple.ext rfl (fun _ => rfl)

end Reindex

section Pullback

variable {Y : Presheaf.{m}} (along : Map Y X)

private def pullTransition {i j : I} (arrow : diagram.Arrow i j) :
    Map ((diagram.projection j).pullback along) ((diagram.projection i).pullback along) where
  apply value := ⟨(value.val.1,(diagram.transition arrow).apply value.val.2),
    (diagram.over arrow value.val.2).trans value.property⟩
  natural value sub := Subtype.ext (Prod.ext rfl ((diagram.transition arrow).natural value.val.2 sub))

/-- Pull back every coordinate and arrow along the same actual
    signed change of parameter. -/
def pullDiagram : Diagram Y I where
  stage i := (diagram.projection i).pullback along
  projection i := (diagram.projection i).pullbackProjection along
  Arrow := diagram.Arrow
  transition := diagram.pullTransition along
  over := by intros; rfl

private def toPullback {d : Nat} (value : (diagram.pullDiagram along).Tuple d) :
    (diagram.limitProjection.pullback along).At d := by
  let underlying : diagram.Tuple d := {
    parameter := along.apply value.parameter
    entries i := (value.entries i).val.2
    over i := (value.entries i).property.trans (congrArg along.apply (value.over i))
    links arrow := congrArg (fun stageCube => stageCube.val.2) (value.links arrow) }
  exact ⟨(value.parameter,underlying),rfl⟩

private def fromPullback {d : Nat} (value : (diagram.limitProjection.pullback along).At d) :
    (diagram.pullDiagram along).Tuple d where
  parameter := value.val.1
  entries i := ⟨(value.val.1,value.val.2.entries i),(value.val.2.over i).trans value.property⟩
  over _ := rfl
  links arrow := Subtype.ext (Prod.ext rfl (value.val.2.links arrow))

/-- Pullback in the cubical slice commutes with this limit. Both
    legs keep exactly the original signed stage cubes. -/
def pullIso : CubicalMaps.Iso (diagram.pullDiagram along).limit (diagram.limitProjection.pullback along) where
  forward := ⟨diagram.toPullback along,fun value sub =>
    Subtype.ext (Prod.ext rfl (Tuple.ext (along.natural value.parameter sub) (fun _ => rfl)))⟩
  backward := ⟨diagram.fromPullback along,fun _ _ => Tuple.ext rfl (fun _ => Subtype.ext rfl)⟩
  backward_forward value := Tuple.ext rfl (fun i => Subtype.ext (Prod.ext (value.over i).symm rfl))
  forward_backward value := Subtype.ext (Prod.ext rfl (Tuple.ext value.property.symm (fun _ => rfl)))

theorem pull_over :
    (diagram.pullIso along).forward.thenMap (diagram.limitProjection.pullbackProjection along) =
      (diagram.pullDiagram along).limitProjection :=
  rfl

theorem pull_stage_read {d : Nat} (value : (diagram.pullDiagram along).Tuple d) (i : I) :
    ((diagram.pullIso along).forward.apply value).val.2.entries i = (value.entries i).val.2 :=
  rfl

end Pullback

end Diagram

namespace VertexPresentation

variable {X Y E : Presheaf.{m}} {p : Map E X} (vertices : VertexPresentation p) (along : Map Y X)

private def readPullFaces {d : Nat} (point : Y.At d)
    (faces : ∀ v : Vertex d, {value : (p.pullback along).At 0 //
      (p.pullbackProjection along).apply value = Y.restrict point (vertexSub v)})
    (v : Vertex d) : {value : E.At 0 // p.apply value = X.restrict (along.apply point) (vertexSub v)} :=
  ⟨(faces v).val.val.2,((faces v).val.property.trans
    (congrArg along.apply (faces v).property)).trans (along.natural point (vertexSub v)).symm⟩

/-- The vertex presentation of an arbitrary signed projection
    survives strict cubical pullback. -/
def pullback : VertexPresentation (p.pullbackProjection along) where
  assemble point faces :=
    let original := vertices.assemble (along.apply point) (readPullFaces along point faces)
    ⟨⟨(point,original.val),original.property⟩,rfl⟩
  agrees point faces v :=
    Subtype.ext (Prod.ext (faces v).property.symm
      (vertices.agrees (along.apply point) (readPullFaces along point faces) v))
  reflects {_} {first next} same faces :=
    Subtype.ext (Prod.ext same
      (vertices.reflects (first.property.trans ((congrArg along.apply same).trans next.property.symm))
        (fun v => congrArg (fun value => value.val.2) (faces v))))

end VertexPresentation

namespace Diagram

variable {X Y : Presheaf.{m}} {I : Type m} (diagram : Diagram X I) (along : Map Y X)
  (presentations : ∀ i, VertexPresentation (diagram.projection i))

include presentations in
/-- After parameter pullback, the CCHM criterion only uses coherent
    tuples over the vertices reached by the actual base map. -/
theorem pull_fillers_iff :
    Nonempty (CubeLifting.HasFillers (diagram.pullDiagram along).limitProjection Cofibrations.original) ↔
      ∀ point : Y.At 0, Nonempty {value : diagram.Tuple 0 // value.parameter = along.apply point} := by
  rw [(diagram.pullDiagram along).fillers_iff (fun i => VertexPresentation.pullback (presentations i) along)]
  constructor
  · intro available point
    obtain ⟨value,over⟩ := available point
    let pulled := (diagram.pullIso along).forward.apply value
    exact ⟨⟨pulled.val.2,pulled.property.trans (congrArg along.apply over)⟩⟩
  · intro available point
    obtain ⟨value,over⟩ := available point
    exact ⟨⟨(diagram.pullIso along).backward.apply ⟨(point,value),over⟩,rfl⟩⟩

end Diagram

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CoherentArityModels.Laws.GuardLifting.AssignmentFamilies.Prescribed.DiagramLimits
