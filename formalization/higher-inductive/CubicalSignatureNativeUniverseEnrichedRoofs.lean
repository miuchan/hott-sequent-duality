import CubicalSignatureNativeUniverseRoofs
import CubicalSignatureNativeUniverseMappingKan

namespace NatCubical.Glue.Sections.SignatureNativeUniverseEnrichedRoofs

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeUniverseRoofs (Model Arrow Marked category classify classify_decodes)
open SignatureAlgebraMapCubes (Parameters forget time)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization
  (Functor Transformation)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.OperationalHypercovers
  (Cocycle)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves

universe u

noncomputable section

variable {B : Context.{u}}

/-- A cube of native maps formed directly on the small fibrant families of the roof category. -/
abbrev Cube (source target : Model B) (rank : Nat) :=
  FamilyMap ((forget source.family.total rank).thenMap source.family.projection) target.family.projection (Map.identityMap B)

namespace Cube

variable {A C D E : Model B} {rank : Nat}

def constant (map : Arrow A C) : Cube A C rank :=
  ⟨(forget A.family.total rank).thenMap map.value, fun point => map.over point.1⟩

abbrev identity (A : Model B) (rank : Nat) : Cube A A rank := constant ((category B).id A)

def restrict (map : Cube A C rank) {degree : Nat} (sub : CubeSub rank degree) : Cube A C degree :=
  ⟨(time A.family.total sub).thenMap map.value, fun point => map.over ((time A.family.total sub).apply point)⟩

def thenMap (first : Cube A C rank) (next : Cube C D rank) : Cube A D rank where
  value := {
    apply point := next.value.apply (first.value.apply point, point.2)
    natural point sub := (next.value.natural (first.value.apply point, point.2) sub).trans
      (congrArg next.value.apply (Prod.ext (first.value.natural point sub) rfl)) }
  over point := (next.over (first.value.apply point, point.2)).trans (first.over point)

theorem identity_thenMap (value : Cube A C rank) : (identity A rank).thenMap value = value := rfl

theorem thenMap_identity (value : Cube A C rank) : value.thenMap (identity C rank) = value := rfl

theorem thenMap_assoc (a : Cube A C rank) (b : Cube C D rank) (c : Cube D E rank) :
    (a.thenMap b).thenMap c = a.thenMap (b.thenMap c) := rfl

theorem thenMap_restrict (first : Cube A C rank) (next : Cube C D rank) {degree : Nat} (sub : CubeSub rank degree) :
    (first.thenMap next).restrict sub = (first.restrict sub).thenMap (next.restrict sub) := rfl

theorem constant_restrict (map : Arrow A C) {degree : Nat} (sub : CubeSub rank degree) :
    (constant (rank := rank) map).restrict sub = constant map := rfl

theorem constant_thenMap (a : Arrow A C) (b : Arrow C D) :
    (constant (rank := rank) a).thenMap (constant b) = constant (a.thenFamily b) := rfl

theorem restrict_id (map : Cube A C rank) : map.restrict CubeSub.identity = map := by
  apply FamilyMap.equal_of_value_eq
  intro d point
  exact congrArg map.value.apply (Prod.ext rfl (congrArg (fun value => value.apply point.2) (cubeMap_identity rank)))

theorem restrict_compose {e f : Nat} (map : Cube A C rank) (one : CubeSub rank e) (two : CubeSub e f) :
    (map.restrict one).restrict two = map.restrict (one.thenDo two) := by
  apply FamilyMap.equal_of_value_eq
  intro d point
  exact congrArg map.value.apply (Prod.ext rfl (congrArg (fun value => value.apply point.2) (cubeMap_compose one two)).symm)

theorem restrict_congruent {e : Nat} (map : Cube A C rank) {one two : CubeSub rank e} (same : CubeEquivalent one two) :
    map.restrict one = map.restrict two := by
  apply FamilyMap.equal_of_value_eq
  intro d point
  exact congrArg map.value.apply (Prod.ext rfl (congrArg (fun value => value.apply point.2) (cubeMap_congruent same)))

def presheaf (A C : Model B) : Presheaf.{u+1} where
  At := Cube A C
  restrict := fun {d e} (value : Cube A C d) (sub : CubeSub d e) => Cube.restrict value sub
  identity := restrict_id
  compose := restrict_compose
  congruent := by
    intro d e value one two same
    exact restrict_congruent value same

/-- Classification retains the mapping presheaf itself, including all its substitutions. -/
theorem presheaf_classify (A C : Model B) :
    presheaf A C = SignatureAlgebraMapCubes.maps (source := classify A) (target := classify C) (Map.identityMap B) := by
  change presheaf A C = presheaf (classify A).family (classify C).family
  exact (congrArg (fun source => presheaf source C) (classify_decodes A)).symm.trans
    (congrArg (presheaf (classify A).family) (classify_decodes C)).symm

private theorem zero_unique {d : Nat} (a b : (representable 0).At d) : a = b := by
  induction a using Quot.ind with
  | mk a =>
    induction b using Quot.ind with
    | mk b => exact congrArg (Quot.mk _) (funext fun coordinate => coordinate.elim0)

def atZero (cube : Cube A C 0) : Arrow A C where
  value := {
    apply point := cube.value.apply (point, (SignatureInferredResultRealization.pointParameter _).apply point)
    natural _ sub := (cube.value.natural _ sub).trans (congrArg cube.value.apply (Prod.ext rfl (zero_unique _ _))) }
  over point := cube.over (point, (SignatureInferredResultRealization.pointParameter _).apply point)

theorem atZero_constant (arrow : Arrow A C) : atZero (constant arrow) = arrow :=
  FamilyMap.equal_of_value_eq fun _ => rfl

theorem constant_atZero (cube : Cube A C 0) : constant (atZero cube) = cube :=
  FamilyMap.equal_of_value_eq fun _ => congrArg cube.value.apply (Prod.ext rfl (zero_unique _ _))

theorem atZero_thenMap (one : Cube A C 0) (two : Cube C D 0) :
    (one.thenMap two).atZero = one.atZero.thenFamily two.atZero := by
  apply FamilyMap.equal_of_value_eq
  intro d point
  exact congrArg two.value.apply (Prod.ext rfl (zero_unique _ _))

end Cube

/-- A roof with its actual marked left leg fixed and its full right map parametrized. -/
structure RankedRoof (source target : Model B) (rank : Nat) where
  apex : Model B
  left : Arrow apex source
  cover : Marked left
  right : Cube apex target rank

namespace RankedRoof

variable {source target : Model B} {rank : Nat}

def restrict (roof : RankedRoof source target rank) {degree : Nat} (sub : CubeSub rank degree) :
    RankedRoof source target degree :=
  ⟨roof.apex, roof.left, roof.cover, roof.right.restrict sub⟩

structure Refinement (first next : RankedRoof source target rank) where
  value : Cube first.apex next.apex rank
  left : value.thenMap (Cube.constant next.left) = Cube.constant first.left
  right : value.thenMap next.right = first.right

namespace Refinement

variable {first next last : RankedRoof source target rank}

theorem ext {a b : Refinement first next} (same : a.value = b.value) : a = b := by
  cases a
  cases b
  cases same
  rfl

def identity (roof : RankedRoof source target rank) : Refinement roof roof :=
  ⟨Cube.identity roof.apex rank, Cube.identity_thenMap _, Cube.identity_thenMap _⟩

def thenMap (a : Refinement first next) (b : Refinement next last) : Refinement first last :=
  ⟨a.value.thenMap b.value, (Cube.thenMap_assoc _ _ _).trans ((congrArg a.value.thenMap b.left).trans a.left),
    (Cube.thenMap_assoc _ _ _).trans ((congrArg a.value.thenMap b.right).trans a.right)⟩

def restrict (refines : Refinement first next) {degree : Nat} (sub : CubeSub rank degree) :
    Refinement (first.restrict sub) (next.restrict sub) :=
  ⟨refines.value.restrict sub,
    (Cube.thenMap_restrict _ _ sub).symm.trans (congrArg (fun cube => Cube.restrict cube sub) refines.left),
    (Cube.thenMap_restrict _ _ sub).symm.trans (congrArg (fun cube => Cube.restrict cube sub) refines.right)⟩

end Refinement

def category (source target : Model B) (rank : Nat) : SortCategory where
  Obj := RankedRoof source target rank
  Hom := Refinement
  id := Refinement.identity
  thenDo := Refinement.thenMap
  id_then _ := Refinement.ext (Cube.identity_thenMap _)
  then_id _ := Refinement.ext (Cube.thenMap_identity _)
  assoc _ _ _ := Refinement.ext (Cube.thenMap_assoc _ _ _)

def restrictFunctor (source target : Model B) {degree : Nat} (sub : CubeSub rank degree) :
    Functor (category source target rank) (category source target degree) where
  obj roof := roof.restrict sub
  map arrow := arrow.restrict sub
  map_id _ := Refinement.ext rfl
  map_comp _ _ := Refinement.ext (Cube.thenMap_restrict _ _ sub)

def ofOrdinary (roof : Cocycle (D := SignatureNativeUniverseRoofs.category B) Marked source target) :
    RankedRoof source target 0 :=
  ⟨roof.apex, roof.left, roof.cover, Cube.constant roof.right⟩

def toOrdinary (roof : RankedRoof source target 0) :
    Cocycle (D := SignatureNativeUniverseRoofs.category B) Marked source target :=
  ⟨roof.apex, roof.left, roof.right.atZero, roof.cover⟩

theorem toOrdinary_ofOrdinary (roof : Cocycle (D := SignatureNativeUniverseRoofs.category B) Marked source target) :
    (ofOrdinary roof).toOrdinary = roof := by
  cases roof
  exact congrArg (fun right => Cocycle.mk _ _ right _) (Cube.atZero_constant _)

theorem ofOrdinary_toOrdinary (roof : RankedRoof source target 0) :
    ofOrdinary roof.toOrdinary = roof := by
  cases roof
  exact congrArg (fun right => RankedRoof.mk _ _ _ right) (Cube.constant_atZero _)

def ordinaryFunctor (source target : Model B) :
    Functor (category source target 0) (SignatureNativeUniverseRoofs.roofs source target) where
  obj := toOrdinary
  map {a b} arrow := ⟨arrow.value.atZero,
    (congrArg arrow.value.atZero.thenFamily (Cube.atZero_constant b.left)).symm.trans
      ((Cube.atZero_thenMap arrow.value (Cube.constant b.left)).symm.trans
        ((congrArg Cube.atZero arrow.left).trans (Cube.atZero_constant a.left))),
    (Cube.atZero_thenMap _ _).symm.trans (congrArg Cube.atZero arrow.right)⟩
  map_id _ := Cocycle.Refinement.ext (D := SignatureNativeUniverseRoofs.category B) (W := Marked) (Cube.atZero_constant _)
  map_comp one two := Cocycle.Refinement.ext (D := SignatureNativeUniverseRoofs.category B) (W := Marked)
    (Cube.atZero_thenMap one.value two.value)

def rankedFunctor (source target : Model B) :
    Functor (SignatureNativeUniverseRoofs.roofs source target) (category source target 0) where
  obj := ofOrdinary
  map arrow := ⟨Cube.constant arrow.value,
    (Cube.constant_thenMap _ _).trans (congrArg Cube.constant arrow.left),
    (Cube.constant_thenMap _ _).trans (congrArg Cube.constant arrow.right)⟩
  map_id _ := Refinement.ext rfl
  map_comp one two := Refinement.ext (Cube.constant_thenMap one.value two.value).symm

theorem ordinary_ranked_value {a b : Cocycle (D := SignatureNativeUniverseRoofs.category B) Marked source target}
    (arrow : Cocycle.Refinement (D := SignatureNativeUniverseRoofs.category B) Marked a b) :
    ((ordinaryFunctor source target).map ((rankedFunctor source target).map arrow)).value = arrow.value :=
  Cube.atZero_constant arrow.value

theorem ranked_ordinary_value {a b : RankedRoof source target 0} (arrow : Refinement a b) :
    ((rankedFunctor source target).map ((ordinaryFunctor source target).map arrow)).value = arrow.value :=
  Cube.constant_atZero arrow.value

end RankedRoof

/-- Retain an actual parametrized section of the original denominator. -/
structure SectionedRoof (source target : Model B) (rank : Nat) extends RankedRoof source target rank where
  selected : Cube source apex rank
  splits : selected.thenMap (Cube.constant left) = Cube.identity source rank

namespace SectionedRoof

variable {source target : Model B} {rank : Nat}

theorem ext {a b : SectionedRoof source target rank} (roof : a.toRankedRoof = b.toRankedRoof)
    (selected : HEq a.selected b.selected) : a = b := by
  cases a
  cases b
  cases roof
  cases selected
  rfl

def evaluate (roof : SectionedRoof source target rank) : Cube source target rank := roof.selected.thenMap roof.right

def restrict (roof : SectionedRoof source target rank) {degree : Nat} (sub : CubeSub rank degree) :
    SectionedRoof source target degree :=
  ⟨roof.toRankedRoof.restrict sub, roof.selected.restrict sub,
    (Cube.thenMap_restrict _ _ sub).symm.trans (congrArg (fun cube => Cube.restrict cube sub) roof.splits)⟩

theorem evaluate_restrict (roof : SectionedRoof source target rank) {degree : Nat} (sub : CubeSub rank degree) :
    (roof.restrict sub).evaluate = roof.evaluate.restrict sub :=
  (Cube.thenMap_restrict _ _ sub).symm

structure Refinement (first next : SectionedRoof source target rank) where
  underlying : RankedRoof.Refinement first.toRankedRoof next.toRankedRoof
  keeps : first.selected.thenMap underlying.value = next.selected

namespace Refinement

variable {first next last : SectionedRoof source target rank}

theorem ext {a b : Refinement first next} (same : a.underlying.value = b.underlying.value) : a = b := by
  cases a
  cases b
  cases RankedRoof.Refinement.ext same
  rfl

def identity (roof : SectionedRoof source target rank) : Refinement roof roof :=
  ⟨RankedRoof.Refinement.identity roof.toRankedRoof, Cube.thenMap_identity _⟩

def thenMap (a : Refinement first next) (b : Refinement next last) : Refinement first last :=
  ⟨a.underlying.thenMap b.underlying, (Cube.thenMap_assoc _ _ _).symm.trans
    ((congrArg (fun value => Cube.thenMap value b.underlying.value) a.keeps).trans b.keeps)⟩

def restrict (refines : Refinement first next) {degree : Nat} (sub : CubeSub rank degree) :
    Refinement (first.restrict sub) (next.restrict sub) :=
  ⟨refines.underlying.restrict sub,
    (Cube.thenMap_restrict _ _ sub).symm.trans (congrArg (fun cube => Cube.restrict cube sub) refines.keeps)⟩

theorem evaluate_eq (a : Refinement first next) : first.evaluate = next.evaluate := by
  exact (congrArg first.selected.thenMap a.underlying.right).symm.trans
    ((Cube.thenMap_assoc _ _ _).symm.trans (congrArg (fun map => Cube.thenMap map next.right) a.keeps))

end Refinement

def category (source target : Model B) (rank : Nat) : SortCategory where
  Obj := SectionedRoof source target rank
  Hom := Refinement
  id := Refinement.identity
  thenDo := Refinement.thenMap
  id_then _ := Refinement.ext (Cube.identity_thenMap _)
  then_id _ := Refinement.ext (Cube.thenMap_identity _)
  assoc _ _ _ := Refinement.ext (Cube.thenMap_assoc _ _ _)

def restrictFunctor (source target : Model B) {degree : Nat} (sub : CubeSub rank degree) :
    Functor (category source target rank) (category source target degree) where
  obj roof := roof.restrict sub
  map arrow := arrow.restrict sub
  map_id _ := Refinement.ext rfl
  map_comp _ _ := Refinement.ext (Cube.thenMap_restrict _ _ sub)

def forgetSections (source target : Model B) (rank : Nat) :
    Functor (category source target rank) (RankedRoof.category source target rank) where
  obj := SectionedRoof.toRankedRoof
  map := Refinement.underlying
  map_id _ := rfl
  map_comp _ _ := rfl

def graph (value : Cube source target rank) : SectionedRoof source target rank :=
  ⟨⟨source, (SignatureNativeUniverseRoofs.category B).id source, Marked.identity source, value⟩,
    Cube.identity source rank, Cube.identity_thenMap _⟩

theorem graph_evaluates (value : Cube source target rank) : (graph value).evaluate = value :=
  Cube.identity_thenMap value

/-- The graph of a mapping cube is initial among the sectioned roofs evaluating to that cube.
    The unique map is the whole specified section of the original denominator. -/
def graphRefinement (value : Cube source target rank) (roof : SectionedRoof source target rank)
    (reads : roof.evaluate = value) : Refinement (graph value) roof :=
  ⟨⟨roof.selected, roof.splits, reads⟩, Cube.identity_thenMap _⟩

theorem graphRefinement_unique (value : Cube source target rank) (roof : SectionedRoof source target rank)
    (reads : roof.evaluate = value) (other : Refinement (graph value) roof) : other = graphRefinement value roof reads :=
  Refinement.ext ((Cube.identity_thenMap other.underlying.value).symm.trans other.keeps)

private def startingVertex (m : Nat) : Fin (m+1) := ⟨0, Nat.zero_lt_succ m⟩

private abbrev fromStart {m : Nat} (position : Fin (m+1)) :
    (Nerve.ordinal m).Hom (startingVertex m) position :=
  ⟨Nat.zero_le position.val⟩

/-- A whole string of strict comparisons of parametrized maps can be sectioned from its first
    roof. All subsequent sections are forced by the actual refinements. -/
def selectSimplex {m : Nat} (simplex : Nerve.Simplex (RankedRoof.category source target rank) m)
    (chosen : Cube source (simplex.obj (startingVertex m)).apex rank)
    (splits : chosen.thenMap (Cube.constant (simplex.obj (startingVertex m)).left) = Cube.identity source rank) :
    Nerve.Simplex (category source target rank) m where
  obj position :=
    ⟨simplex.obj position, chosen.thenMap (simplex.map (fromStart position)).value,
      (Cube.thenMap_assoc _ _ _).trans
        ((congrArg chosen.thenMap (simplex.map (fromStart position)).left).trans splits)⟩
  map {a b} arrow := ⟨simplex.map arrow, by
    refine (Cube.thenMap_assoc _ _ _).trans ?_
    exact congrArg (fun refinement => chosen.thenMap refinement.value)
      ((simplex.map_comp (fromStart a) arrow).symm.trans
        (congrArg simplex.map (Subsingleton.elim ((Nerve.ordinal m).thenDo (fromStart a) arrow) (fromStart b))))⟩
  map_id position := Refinement.ext (congrArg RankedRoof.Refinement.value (simplex.map_id position))
  map_comp one next := Refinement.ext (congrArg RankedRoof.Refinement.value (simplex.map_comp one next))

theorem selectSimplex_forget {m : Nat} (simplex : Nerve.Simplex (RankedRoof.category source target rank) m)
    (chosen : Cube source (simplex.obj (startingVertex m)).apex rank)
    (splits : chosen.thenMap (Cube.constant (simplex.obj (startingVertex m)).left) = Cube.identity source rank) :
    Nerve.map (forgetSections source target rank) (selectSimplex simplex chosen splits) = simplex := rfl

theorem selectSimplex_start {m : Nat} (simplex : Nerve.Simplex (RankedRoof.category source target rank) m)
    (chosen : Cube source (simplex.obj (startingVertex m)).apex rank)
    (splits : chosen.thenMap (Cube.constant (simplex.obj (startingVertex m)).left) = Cube.identity source rank) :
    ((selectSimplex simplex chosen splits).obj (startingVertex m)).selected = chosen := by
  have same := (congrArg simplex.map (Subsingleton.elim (fromStart (startingVertex m)) ((Nerve.ordinal m).id _))).trans
    (simplex.map_id (startingVertex m))
  exact (congrArg (fun refinement => chosen.thenMap refinement.value) same).trans (Cube.thenMap_identity chosen)

theorem selectSimplex_selected {m : Nat} (simplex : Nerve.Simplex (category source target rank) m)
    (position : Fin (m+1)) :
    ((selectSimplex (Nerve.map (forgetSections source target rank) simplex)
      (simplex.obj (startingVertex m)).selected (simplex.obj (startingVertex m)).splits).obj position).selected =
    (simplex.obj position).selected :=
  (simplex.map (fromStart position)).keeps

theorem simplex_ext {m : Nat} {first next : Nerve.Simplex (category source target rank) m}
    (objects : first.obj = next.obj)
    (arrows : ∀ {a b} (edge : (Nerve.ordinal m).Hom a b), HEq (first.map edge).underlying.value (next.map edge).underlying.value) :
    first = next := by
  cases first with
  | mk firstObj firstMap firstId firstComp =>
    cases next with
    | mk nextObj nextMap nextId nextComp =>
      cases objects
      have maps : @firstMap = @nextMap := by
        funext a b arrow
        exact Refinement.ext (eq_of_heq (arrows arrow))
      cases maps
      rfl

theorem selectSimplex_exact {m : Nat} (simplex : Nerve.Simplex (category source target rank) m) :
    selectSimplex (Nerve.map (forgetSections source target rank) simplex)
      (simplex.obj (startingVertex m)).selected (simplex.obj (startingVertex m)).splits = simplex := by
  apply simplex_ext
  · funext position
    exact SectionedRoof.ext rfl (heq_of_eq (selectSimplex_selected simplex position))
  · intro a b edge
    rfl

/-- The reconstruction of the whole sectioned simplex commutes with every exterior restriction. -/
theorem selectSimplex_restrict {m degree : Nat} (simplex : Nerve.Simplex (RankedRoof.category source target rank) m)
    (chosen : Cube source (simplex.obj (startingVertex m)).apex rank)
    (splits : chosen.thenMap (Cube.constant (simplex.obj (startingVertex m)).left) = Cube.identity source rank)
    (sub : CubeSub rank degree) :
    Nerve.map (restrictFunctor source target sub) (selectSimplex simplex chosen splits) =
      selectSimplex (Nerve.map (RankedRoof.restrictFunctor source target sub) simplex) (chosen.restrict sub)
        ((Cube.thenMap_restrict _ _ sub).symm.trans (congrArg (fun cube => Cube.restrict cube sub) splits)) := by
  apply simplex_ext
  · funext position
    exact SectionedRoof.ext rfl (heq_of_eq (Cube.thenMap_restrict chosen (simplex.map (fromStart position)).value sub))
  · intro a b edge
    rfl

/-- Augment the actual horizontal nerve simplex by its evaluated map. The graph of that map
    contracts the entire simplex by the unique original section refinements at each vertex. -/
def simplexGraphHomotopy {m : Nat} (simplex : Nerve.Simplex (category source target rank) m) :
    let f := (simplex.obj (startingVertex m)).evaluate
    let constantGraph : Nerve.Simplex (category source target rank) m :=
      ⟨fun _ => graph f, fun _ => Refinement.identity _, fun _ => rfl,
        fun _ _ => (category source target rank).id_then _ |>.symm⟩
    Transformation constantGraph simplex := by
  refine ⟨fun position => graphRefinement _ (simplex.obj position) (Refinement.evaluate_eq (simplex.map (fromStart position))).symm, ?_⟩
  intro a b arrow
  let reads := (Refinement.evaluate_eq (simplex.map (fromStart b))).symm
  exact (graphRefinement_unique _ _ reads _).trans (graphRefinement_unique _ _ reads _).symm

end SectionedRoof

end
end NatCubical.Glue.Sections.SignatureNativeUniverseEnrichedRoofs
