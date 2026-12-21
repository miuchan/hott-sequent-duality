import CubicalSignatureNativeUniverseMappingPaths
import CubicalSignatureAlgebraMapCubes
import CubicalSignatureHypercoverLocalization
import CubicalSignatureGuardedDerivedInitiality

namespace NatCubical.Glue.Sections.SignatureNativeUniverseRoofs

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeAlgebraMaps (UniverseField)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownDenominators
  (UniformFillers)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.OperationalHypercovers
  (Pullback HypercoverSystem Cocycle)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization
  (Inverse Functor)

universe u

noncomputable section

variable {B : Context.{u}}

abbrev Model (B : Context.{u}) := Fibrant.{u+1,u} B

/-- Native small fibrant families with arbitrary natural maps over the fixed
    external base. An arrow can change the actual Russell code. -/
abbrev Arrow (source target : Model B) :=
  FamilyMap source.family.projection target.family.projection (Map.identityMap B)

def category (B : Context.{u}) : SortCategory where
  Obj := Model B
  Hom := Arrow
  id model := FamilyMap.identityFamily model.family.projection
  thenDo := FamilyMap.thenFamily
  id_then _ := FamilyMap.equal_of_value_eq fun _ => rfl
  then_id _ := FamilyMap.equal_of_value_eq fun _ => rfl
  assoc _ _ _ := FamilyMap.equal_of_value_eq fun _ => rfl

def classify (model : Model B) : UniverseField.{u} := ⟨B, model.classify⟩

theorem classify_decodes (model : Model B) : (classify model).family = model :=
  Russell.decodeFibrant_classify model

variable {source middle target : Model B}

/-- Mark only arrows with uniform lifts against the original CCHM faces. -/
def Marked (arrow : Arrow source target) : Prop :=
  Nonempty (UniformFillers (over := arrow.value) Cofibrations.original)

namespace Marked

theorem identity (model : Model B) : Marked ((category B).id model) :=
  ⟨UniformFillers.identity model.family.total Cofibrations.original⟩

theorem thenMap {a : Arrow source middle} {b : Arrow middle target} (h : Marked a) (k : Marked b) :
    Marked (a.thenFamily b) := by
  obtain ⟨first⟩ := h
  obtain ⟨next⟩ := k
  exact ⟨first.compose next⟩

theorem ofInverse {arrow : Arrow source target} (inverse : Inverse (E := category B) arrow) : Marked arrow := by
  refine ⟨UniformFillers.retract (larger := Map.identityMap target.family.total) ?_ (UniformFillers.identity _ _)⟩
  exact {
    intoDomain := arrow.value
    backDomain := inverse.inv.value
    intoBase := Map.identityMap _
    backBase := Map.identityMap _
    intoSquare := fun _ => rfl
    backSquare := fun point => congrArg (fun map : Arrow target target => map.value.apply point) inverse.inv_forward
    domainCancel := fun point => congrArg (fun map : Arrow source source => map.value.apply point) inverse.forward_inv
    baseCancel := fun _ => rfl }

end Marked

section Pullback

variable (a : Arrow source target) (b : Arrow middle target)

/-- The pullback fibre is small. Only its two original fibre elements
    and the equation between their actual images are stored. -/
structure Pair {d : Nat} (base : B.At d) where
  left : source.family.fibre base
  right : middle.family.fibre base
  agrees : b.value.apply ⟨base, right⟩ = a.value.apply ⟨base, left⟩

private theorem pair_heq {d : Nat} {p q : B.At d} {x : Pair a b p} {y : Pair a b q}
    (base : p = q) (left : HEq x.left y.left) (right : HEq x.right y.right) : HEq x y := by
  cases base
  cases x
  cases y
  cases left
  cases right
  rfl

def pairedDisplay : Displayed.{u+1,u} B where
  fibre := Pair a b
  restrict value sub := ⟨source.family.restrict value.left sub, middle.family.restrict value.right sub,
    (b.value.natural _ sub).symm.trans
      ((congrArg (fun point => target.family.total.restrict point sub) value.agrees).trans (a.value.natural _ sub))⟩
  identity value := pair_heq a b (B.identity _) (source.family.identity value.left) (middle.family.identity value.right)
  compose value first next := pair_heq a b (B.compose _ first next)
    (source.family.compose value.left first next) (middle.family.compose value.right first next)
  congruent value _ _ agreement := pair_heq a b (B.congruent _ agreement)
    (source.family.congruent value.left agreement) (middle.family.congruent value.right agreement)

def pairedLeft : Map (pairedDisplay a b).total source.family.total :=
  ⟨fun point => ⟨point.1, point.2.left⟩, fun _ _ => rfl⟩

def pairedRight : Map (pairedDisplay a b).total middle.family.total :=
  ⟨fun point => ⟨point.1, point.2.right⟩, fun _ _ => rfl⟩

private theorem paired_ext {d : Nat} {x y : (pairedDisplay a b).total.At d}
    (left : (pairedLeft a b).apply x = (pairedLeft a b).apply y)
    (right : (pairedRight a b).apply x = (pairedRight a b).apply y) : x = y := by
  have base := congrArg Sigma.fst left
  refine Sigma.ext base (pair_heq a b base ?_ ?_)
  · exact Sigma.ext_iff.mp left |>.2
  · exact Sigma.ext_iff.mp right |>.2

abbrev literal := b.value.pullback a.value

def pack : Map (pairedDisplay a b).total (literal a b) where
  apply point := ⟨((pairedLeft a b).apply point, (pairedRight a b).apply point), point.2.agrees⟩
  natural _ _ := rfl

private theorem sameBase {d : Nat} (point : (literal a b).At d) : point.val.2.1 = point.val.1.1 :=
  (b.over point.val.2).symm.trans ((congrArg target.family.projection.apply point.property).trans (a.over point.val.1))

private theorem rebased_right {d : Nat} {p : B.At d} (value : middle.family.total.At d) (over : value.1 = p) :
    (⟨p, cast (congrArg middle.family.fibre over) value.2⟩ : middle.family.total.At d) = value := by
  cases value with
  | mk base member =>
    cases over
    rfl

private def unpackPoint {d : Nat} (point : (literal a b).At d) : (pairedDisplay a b).total.At d :=
  ⟨point.val.1.1, ⟨point.val.1.2, cast (congrArg middle.family.fibre (sameBase a b point)) point.val.2.2,
    (congrArg b.value.apply (rebased_right point.val.2 (sameBase a b point))).trans point.property⟩⟩

private theorem unpackPoint_left {d : Nat} (point : (literal a b).At d) :
    (pairedLeft a b).apply (unpackPoint a b point) = point.val.1 :=
  rfl

private theorem unpackPoint_right {d : Nat} (point : (literal a b).At d) :
    (pairedRight a b).apply (unpackPoint a b point) = point.val.2 :=
  rebased_right point.val.2 (sameBase a b point)

def unpack : Map (literal a b) (pairedDisplay a b).total where
  apply := unpackPoint a b
  natural point sub := by
    apply paired_ext a b
    · exact (congrArg (fun value => source.family.total.restrict value sub) (unpackPoint_left a b point)).trans
        (unpackPoint_left a b ((literal a b).restrict point sub)).symm
    · exact (congrArg (fun value => middle.family.total.restrict value sub) (unpackPoint_right a b point)).trans
        (unpackPoint_right a b ((literal a b).restrict point sub)).symm

theorem unpack_pack {d : Nat} (point : (pairedDisplay a b).total.At d) :
    (unpack a b).apply ((pack a b).apply point) = point :=
  paired_ext a b (unpackPoint_left a b _) (unpackPoint_right a b _)

theorem pack_unpack {d : Nat} (point : (literal a b).At d) :
    (pack a b).apply ((unpack a b).apply point) = point :=
  Subtype.ext (Prod.ext (unpackPoint_left a b point) (unpackPoint_right a b point))

def pullbackUniform (witness : UniformFillers (over := b.value) Cofibrations.original) :
    UniformFillers (over := pairedLeft a b) Cofibrations.original :=
  UniformFillers.retract (larger := b.value.pullbackProjection a.value) {
    intoDomain := pack a b
    backDomain := unpack a b
    intoBase := Map.identityMap _
    backBase := Map.identityMap _
    intoSquare := fun _ => rfl
    backSquare := unpackPoint_left a b
    domainCancel := unpack_pack a b
    baseCancel := fun _ => rfl } (witness.pullback a.value)

def pullbackModel (witness : UniformFillers (over := b.value) Cofibrations.original) : Model B :=
  ⟨pairedDisplay a b, DependentSum.composedKan source.kan (pullbackUniform a b witness).kan⟩

variable (witness : UniformFillers (over := b.value) Cofibrations.original)

def toLeft : Arrow (pullbackModel a b witness) source := ⟨pairedLeft a b, fun _ => rfl⟩
def toRight : Arrow (pullbackModel a b witness) middle := ⟨pairedRight a b, fun _ => rfl⟩

variable {test : Model B} (p : Arrow test source) (q : Arrow test middle)
  (agrees : p.thenFamily a = q.thenFamily b)

private def pairMap : Map test.family.total (literal a b) where
  apply point := ⟨(p.value.apply point, q.value.apply point), (congrArg (fun arrow => arrow.value.apply point) agrees).symm⟩
  natural point sub := Subtype.ext (Prod.ext (p.value.natural point sub) (q.value.natural point sub))

def lift : Arrow test (pullbackModel a b witness) :=
  ⟨(pairMap a b p q agrees).thenMap (unpack a b), p.over⟩

theorem lift_left : (lift a b witness p q agrees).thenFamily (toLeft a b witness) = p :=
  FamilyMap.equal_of_value_eq fun point => unpackPoint_left a b ((pairMap a b p q agrees).apply point)

theorem lift_right : (lift a b witness p q agrees).thenFamily (toRight a b witness) = q :=
  FamilyMap.equal_of_value_eq fun point => unpackPoint_right a b ((pairMap a b p q agrees).apply point)

theorem lift_unique (other : Arrow test (pullbackModel a b witness))
    (left : other.thenFamily (toLeft a b witness) = p) (right : other.thenFamily (toRight a b witness) = q) :
    other = lift a b witness p q agrees := by
  apply FamilyMap.equal_of_value_eq
  intro d point
  exact paired_ext a b
    (congrArg (fun map => map.value.apply point) (left.trans (lift_left a b witness p q agrees).symm))
    (congrArg (fun map => map.value.apply point) (right.trans (lift_right a b witness p q agrees).symm))

def chosenPullback : Pullback (D := category B) a b where
  apex := pullbackModel a b witness
  left := toLeft a b witness
  right := toRight a b witness
  square := FamilyMap.equal_of_value_eq fun point => point.2.agrees.symm
  lift p q same := lift a b witness p q same
  lift_left p q same := lift_left a b witness p q same
  lift_right p q same := lift_right a b witness p q same
  unique p q same candidate left right := lift_unique a b witness p q same candidate left right

end Pullback

def hypercovers (B : Context.{u}) : HypercoverSystem (D := category B) Marked where
  identities := Marked.identity
  composition := Marked.thenMap
  isomorphisms inverse := inverse.elim Marked.ofInverse
  baseChange a b covered :=
    let witness := Classical.choice covered
    ⟨chosenPullback a b witness, ⟨pullbackUniform a b witness⟩⟩

/-- The actual roof category, including both triangles on each refinement. -/
def roofs (source target : Model B) : SortCategory := Cocycle.category (D := category B) Marked source target

def components (B : Context.{u}) : SortCategory := SignatureHypercoverLocalization.category (hypercovers B)

def includeGraphs (B : Context.{u}) : Functor (category B) (components B) :=
  SignatureHypercoverLocalization.includeGraphs (hypercovers B)

section Representatives

open SignatureHypercoverSpanComposition (graph)
open SignatureHypercoverLocalization (ofRoof refine_eq)

variable {X Y Z : Model B}

/-- An original-face marking supplies a section at the empty face. The
    chosen uniform lift makes it a natural map, not a pointwise choice. -/
def markedSection (arrow : Arrow X Y) (marked : Marked arrow) : Arrow Y X :=
  let lift := (Classical.choice marked).contractedFibres
  ⟨lift.centre, fun point => (arrow.over (lift.centre.apply point)).symm.trans
    (congrArg Y.family.projection.apply (lift.sectionAt point))⟩

theorem markedSection_split (arrow : Arrow X Y) (marked : Marked arrow) :
    (markedSection arrow marked).thenFamily arrow = FamilyMap.identityFamily Y.family.projection :=
  FamilyMap.equal_of_value_eq ((Classical.choice marked).contractedFibres.sectionAt)

abbrev Roof (source target : Model B) := Cocycle (D := category B) Marked source target

def selectedMap (roof : Roof X Y) : Arrow X Y :=
  (markedSection roof.left roof.cover).thenFamily roof.right

def selectedMap_refinement (roof : Roof X Y) :
    Cocycle.Refinement (D := category B) Marked (graph (hypercovers B) (selectedMap roof)) roof :=
  ⟨markedSection roof.left roof.cover, markedSection_split roof.left roof.cover, rfl⟩

theorem selectedMap_represents (roof : Roof X Y) :
    (includeGraphs B).map (selectedMap roof) = ofRoof roof :=
  refine_eq (selectedMap_refinement roof)

theorem graph_surjective : Function.Surjective (@(includeGraphs B).map X Y) := by
  intro other
  refine Quotient.inductionOn other ?_
  intro roof
  exact ⟨selectedMap roof, selectedMap_represents roof⟩

/-- The actual native mapping path of any decoded arrow is a roof whose
    left leg belongs to the original-face class. -/
def mappingPathRoof (arrow : Arrow X Y) : Roof X Y :=
  ⟨(SignatureNativeUniverseMappingPaths.model arrow).family,
    SignatureNativeUniverseMappingPaths.nativeFirst arrow, SignatureNativeUniverseMappingPaths.nativeLast arrow,
    ⟨SignatureNativeUniverseMappingPaths.nativeFirstUniform arrow⟩⟩

def mappingPath_refinement (arrow : Arrow X Y) :
    Cocycle.Refinement (D := category B) Marked (graph (hypercovers B) arrow) (mappingPathRoof arrow) :=
  ⟨SignatureNativeUniverseMappingPaths.nativeGraph arrow, SignatureNativeUniverseMappingPaths.nativeGraph_first arrow,
    SignatureNativeUniverseMappingPaths.nativeGraph_last arrow⟩

theorem mappingPath_represents (arrow : Arrow X Y) :
    (includeGraphs B).map arrow = ofRoof (mappingPathRoof arrow) :=
  refine_eq (mappingPath_refinement arrow)

end Representatives

section PathComponents

open SignatureHypercoverSpanComposition (graph)
open SignatureHypercoverLocalization (connected ofRoof refine_eq)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves

variable {X Y : Model B}

/-- Paths are the actual relative native fibre maps with one extra cube
    coordinate. The relation allows arbitrary finite zigzags. -/
inductive NativeConnected : Arrow X Y → Arrow X Y → Prop where
  | refl (value : Arrow X Y) : NativeConnected value value
  | path (line : RelativeMapHomotopy X.family.projection Y.family.projection) :
      NativeConnected (line.atEnd false) (line.atEnd true)
  | symm {a b : Arrow X Y} : NativeConnected a b → NativeConnected b a
  | trans {a b c : Arrow X Y} : NativeConnected a b → NativeConnected b c → NativeConnected a c

section ActualPath

open SignatureNativeUniverseMappingPaths (first last triples trajectory trajectory_last firstUniform)

variable (line : RelativeMapHomotopy X.family.projection Y.family.projection)

private def lineLiteral : Map X.family.total (SignatureNativeUniverseMappingPaths.literal (line.atEnd false)) where
  apply point := ⟨(point, line.line point), Subtype.ext (Prod.ext rfl (line.lineAt point))⟩
  natural point sub := Subtype.ext (Prod.ext rfl (line.natural point sub))

private def lineGraph : Arrow X (triples (line.atEnd false)) :=
  ⟨(lineLiteral line).thenMap (SignatureNativeUniverseMappingPaths.unpack (line.atEnd false)), fun _ => rfl⟩

private theorem lineGraph_last : (lineGraph line).thenFamily (last (line.atEnd false)) = line.atEnd true := by
  let a := line.atEnd false
  apply FamilyMap.equal_of_value_eq
  intro d point
  let actual := (lineLiteral line).apply point
  let encoded := (SignatureNativeUniverseMappingPaths.unpack a).apply actual
  have name : (trajectory a).line encoded = line.line point :=
    congrArg (fun (value : (SignatureNativeUniverseMappingPaths.literal a).At d) => value.val.2)
      (SignatureNativeUniverseMappingPaths.pack_unpack a actual)
  exact (congrArg (fun map => map.value.apply encoded) (trajectory_last a)).symm.trans
    (congrArg (fun path => Y.family.total.restrict path (CubeSub.close true)) name)

/-- The two native endpoint graphs refine the same actual mapping path roof. -/
theorem graph_path : (includeGraphs B).map (line.atEnd false) = (includeGraphs B).map (line.atEnd true) := by
  let a := line.atEnd false
  let roof : Roof X Y := ⟨triples a, first a, last a, ⟨firstUniform a⟩⟩
  let lower : Cocycle.Refinement (D := category B) Marked (graph (hypercovers B) a) roof :=
    ⟨SignatureNativeUniverseMappingPaths.graph a, SignatureNativeUniverseMappingPaths.graph_first a,
      SignatureNativeUniverseMappingPaths.graph_last a⟩
  let upper : Cocycle.Refinement (D := category B) Marked (graph (hypercovers B) (line.atEnd true)) roof :=
    ⟨lineGraph line, FamilyMap.equal_of_value_eq (fun _ => rfl), lineGraph_last line⟩
  exact (refine_eq lower).trans (refine_eq upper).symm

end ActualPath

private theorem selectedGraph (f : Arrow X Y) : selectedMap (graph (hypercovers B) f) = f := by
  have same : markedSection ((category B).id X) ((hypercovers B).identities X) = (category B).id X :=
    markedSection_split ((category B).id X) ((hypercovers B).identities X)
  exact congrArg (fun sectionValue => sectionValue.thenFamily f) same

section ActualRefinement

variable (roof : Roof X Y) (sectionValue : Arrow X roof.apex)
  (split : sectionValue.thenFamily roof.left = (category B).id X)

private abbrev contraction := (Classical.choice roof.cover).contractedFibres

include split

private theorem sectionPoint {d : Nat} (point : X.family.total.At d) :
    roof.left.value.apply (sectionValue.value.apply point) = point :=
  congrArg (fun map => map.value.apply point) split

private def sectionPath : RelativeMapHomotopy X.family.projection Y.family.projection where
  line point := roof.right.value.apply ((contraction roof).line (sectionValue.value.apply point))
  lineAt point := by
    let line := (contraction roof).line (sectionValue.value.apply point)
    exact (roof.right.over line).trans ((roof.left.over line).symm.trans
      ((congrArg X.family.projection.apply ((contraction roof).overLine (sectionValue.value.apply point))).trans
        (congrArg (fun value => B.restrict (X.family.projection.apply value) CubeSub.weaken) (sectionPoint roof sectionValue split point))))
  natural point sub := (roof.right.value.natural _ sub.lift).trans (congrArg roof.right.value.apply
    (((contraction roof).natural (sectionValue.value.apply point) sub).trans
      (congrArg (contraction roof).line (sectionValue.value.natural point sub))))

private theorem sectionPath_false : (sectionPath roof sectionValue split).atEnd false = selectedMap roof := by
  apply FamilyMap.equal_of_value_eq
  intro d point
  exact (roof.right.value.natural _ (CubeSub.close false)).trans
    ((congrArg roof.right.value.apply ((contraction roof).lower (sectionValue.value.apply point))).trans
      (congrArg (fun site => roof.right.value.apply ((contraction roof).centre.apply site)) (sectionPoint roof sectionValue split point)))

private theorem sectionPath_true : (sectionPath roof sectionValue split).atEnd true = sectionValue.thenFamily roof.right := by
  apply FamilyMap.equal_of_value_eq
  intro d point
  exact (roof.right.value.natural _ (CubeSub.close true)).trans
    (congrArg roof.right.value.apply ((contraction roof).upper (sectionValue.value.apply point)))

end ActualRefinement

private theorem refinement_connected {before after : Roof X Y}
    (move : Cocycle.Refinement (D := category B) Marked before after) :
    NativeConnected (selectedMap before) (selectedMap after) := by
  let sectionValue := markedSection before.left before.cover
  let atNext := sectionValue.thenFamily move.value
  have split : atNext.thenFamily after.left = (category B).id X :=
    (congrArg sectionValue.thenFamily move.left).trans (markedSection_split before.left before.cover)
  have compare : atNext.thenFamily after.right = selectedMap before := congrArg sectionValue.thenFamily move.right
  let path := sectionPath after atNext split
  have source : path.atEnd false = selectedMap after := sectionPath_false after atNext split
  have target : path.atEnd true = selectedMap before := (sectionPath_true after atNext split).trans compare
  exact .symm (source ▸ target ▸ NativeConnected.path path)

private theorem edgePath_connected : ∀ {a b : Roof X Y}, Nerve.EdgePath (roofs X Y) a b →
    NativeConnected (selectedMap a) (selectedMap b)
  | _, _, .constant _ => .refl _
  | _, _, .edge arrow => refinement_connected arrow
  | _, _, .backward arrow => .symm (refinement_connected arrow)
  | _, _, .thenPath first next => .trans (edgePath_connected first) (edgePath_connected next)

/-- Two strict graph classes agree exactly when their native relative
    paths agree at the level of connected components. -/
theorem graph_eq_iff_connected (a b : Arrow X Y) :
    (includeGraphs B).map a = (includeGraphs B).map b ↔ NativeConnected a b := by
  constructor
  · intro same
    have relation : (connected (roofs X Y)).r (graph (hypercovers B) a) (graph (hypercovers B) b) := Quotient.exact same
    obtain ⟨path⟩ := relation
    simpa only [selectedGraph] using edgePath_connected path
  · intro relation
    induction relation with
    | refl => rfl
    | path line => exact graph_path line
    | symm _ induction => exact induction.symm
    | trans _ _ first next => exact first.trans next

def pathSetoid (X Y : Model B) : Setoid (Arrow X Y) where
  r := NativeConnected
  iseqv := ⟨NativeConnected.refl, NativeConnected.symm, NativeConnected.trans⟩

abbrev PathComponents (X Y : Model B) := Quotient (pathSetoid X Y)

def pathClass (value : Arrow X Y) : PathComponents X Y := Quotient.mk _ value

def componentsFromPaths : PathComponents X Y → (components B).Hom X Y :=
  Quotient.lift (includeGraphs B).map fun a b known => (graph_eq_iff_connected a b).mpr known

def pathsFromComponents : (components B).Hom X Y → PathComponents X Y :=
  Quotient.lift (fun roof : Roof X Y => pathClass (selectedMap roof))
    (fun _ _ ⟨chain⟩ => Quotient.sound (edgePath_connected chain))

theorem components_paths (value : (components B).Hom X Y) : componentsFromPaths (pathsFromComponents value) = value :=
  Quotient.inductionOn value selectedMap_represents

theorem paths_components (value : PathComponents X Y) : pathsFromComponents (componentsFromPaths value) = value :=
  Quotient.inductionOn value fun arrow => congrArg pathClass (selectedGraph arrow)

def thenPathClass {Z : Model B} (a : PathComponents X Y) (b : PathComponents Y Z) : PathComponents X Z :=
  Quotient.liftOn₂ a b (fun first next => pathClass (first.thenFamily next)) fun first next first' next' left right => by
    apply Quotient.sound
    apply (graph_eq_iff_connected (first.thenFamily next) (first'.thenFamily next')).mp
    let graphing := includeGraphs B
    have firstAgrees := (graph_eq_iff_connected first first').mpr left
    have nextAgrees := (graph_eq_iff_connected next next').mpr right
    exact (graphing.map_comp first next).trans
      ((congrArg (fun f => (components B).thenDo f (graphing.map next)) firstAgrees).trans
        ((congrArg ((components B).thenDo (graphing.map first')) nextAgrees).trans (graphing.map_comp first' next').symm))

/-- The inverse component maps retain the original composition of native arrows. -/
theorem componentsFromPaths_then {Z : Model B} (a : PathComponents X Y) (b : PathComponents Y Z) :
    componentsFromPaths (thenPathClass a b) = (components B).thenDo (componentsFromPaths a) (componentsFromPaths b) :=
  Quotient.inductionOn₂ a b fun first next => (includeGraphs B).map_comp first next

end PathComponents

section LiteralRankOne

open SignatureAlgebraMapCubes (At atOne atZero ofLine atOne_end atOne_ofLine)

variable {a b : Map B russellUniverse.{u}}

private abbrev codeCube (rank : Nat) :=
  At (source := (⟨B, a⟩ : UniverseField.{u})) (target := (⟨B, b⟩ : UniverseField.{u})) (Map.identityMap B) rank

/-- The generating native path relation is the actual rank-one cube
    of the full decoded map presheaf, with the original two rank-zero reads. -/
theorem rankOne_matching (lower upper : Arrow (Russell.decodeFibrant a) (Russell.decodeFibrant b)) :
    (∃ line : RelativeMapHomotopy (Russell.decodeFibrant a).family.projection (Russell.decodeFibrant b).family.projection,
      line.atEnd false = lower ∧ line.atEnd true = upper) ↔
      ∃ cube : codeCube (a := a) (b := b) 1,
        atZero (SignatureAlgebraMapCubes.restrict cube (CubeSub.close false : CubeSub 1 0)) = lower ∧
        atZero (SignatureAlgebraMapCubes.restrict cube (CubeSub.close true : CubeSub 1 0)) = upper := by
  constructor
  · rintro ⟨line, left, right⟩
    let cube : codeCube (a := a) (b := b) 1 := ofLine line
    have reads : atOne cube = line := atOne_ofLine (source := ⟨B,a⟩) (target := ⟨B,b⟩) (base := Map.identityMap B) line
    exact ⟨cube, (atOne_end cube false).symm.trans ((congrArg (fun path => path.atEnd false) reads).trans left),
      (atOne_end cube true).symm.trans ((congrArg (fun path => path.atEnd true) reads).trans right)⟩
  · rintro ⟨cube, left, right⟩
    exact ⟨atOne cube, (atOne_end cube false).trans left, (atOne_end cube true).trans right⟩

end LiteralRankOne

end
end NatCubical.Glue.Sections.SignatureNativeUniverseRoofs
