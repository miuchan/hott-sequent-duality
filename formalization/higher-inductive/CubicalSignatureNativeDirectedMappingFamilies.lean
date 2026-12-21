import CubicalSignatureNativePrefixDirectedPullbacks
import CubicalSignatureNativeAttachmentMappingFamilies

namespace NatCubical.Glue.Sections.SignatureNativeDirectedMappingFamilies

open BoundSides (CubeSub)
open PrincipalMatching (DirectedStages)
open SignatureNativePrefixDirectedSlice (Chain Cocone isoOfBijective)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CubicalMaps
  (Iso)

universe z u v q w

noncomputable section

/-- The pointwise product, allowing the parameter and the stage
    carriers to live in different universes. -/
def Product (S : Presheaf.{u}) (Q : Presheaf.{q}) : Presheaf.{max u q} where
  At d := S.At d × Q.At d
  restrict point sub := (S.restrict point.1 sub, Q.restrict point.2 sub)
  identity point := Prod.ext (S.identity point.1) (Q.identity point.2)
  compose point first next := Prod.ext (S.compose point.1 first next) (Q.compose point.2 first next)
  congruent := fun {_ _} point {_ _} same => Prod.ext (S.congruent point.1 same) (Q.congruent point.2 same)

def tensor {S : Presheaf.{u}} {T : Presheaf.{v}} {Q : Presheaf.{q}} {R : Presheaf.{w}}
    (carrier : Map S T) (parameter : Map Q R) : Map (Product S Q) (Product T R) :=
  ⟨fun point => (carrier.apply point.1, parameter.apply point.2), fun point sub =>
    Prod.ext (carrier.natural point.1 sub) (parameter.natural point.2 sub)⟩

variable {stages : DirectedStages.{z}} (chain : Chain.{z,u} stages) (Q : Presheaf.{q})

def productChain : Chain stages where
  stage a := Product (chain.stage a) Q
  advance step := tensor (chain.advance step) (Map.identityMap Q)
  identity point := Prod.ext (chain.identity point.1) rfl
  compose first next point := Prod.ext (chain.compose first next point.1) rfl

def stageLeg (a : stages.Stage) : Map ((productChain chain Q).stage a) (Product chain.colimit Q) :=
  tensor (chain.inclusion a) (Map.identityMap Q)

theorem stageLeg_advance {a b : stages.Stage} (step : stages.reaches a b) :
    ((productChain chain Q).advance step).thenMap (stageLeg chain Q b) = stageLeg chain Q a :=
  congrArg (fun move => tensor move (Map.identityMap Q)) (chain.inclusion_advance step)

def productCone : Cocone (productChain chain Q) (Product chain.colimit Q) :=
  ⟨stageLeg chain Q, stageLeg_advance chain Q⟩

private theorem comparison_injective (d : Nat) :
    Function.Injective (@(productCone chain Q).factor.apply d) := by
  intro x y same
  obtain ⟨a, x, rfl⟩ := (productChain chain Q).represented x
  obtain ⟨b, y, rfl⟩ := (productChain chain Q).represented y
  have onCarriers : (chain.inclusion a).apply x.1 = (chain.inclusion b).apply y.1 := congrArg Prod.fst same
  have onParams : x.2 = y.2 := congrArg Prod.snd same
  obtain ⟨c, first, next, equal⟩ := (chain.inclusion_equal_iff _ _).mp onCarriers
  exact ((productChain chain Q).inclusion_equal_iff x y).mpr ⟨c, first, next, Prod.ext equal onParams⟩

private theorem comparison_surjective (d : Nat) :
    Function.Surjective (@(productCone chain Q).factor.apply d) := by
  rintro ⟨value, parameter⟩
  obtain ⟨a, point, rfl⟩ := chain.represented value
  exact ⟨((productChain chain Q).inclusion a).apply (point, parameter), rfl⟩

/-- Actual directed colimits commute with one fixed external
    parameter of any cardinality, with exact original stage reads. -/
def productIso : Iso (productChain chain Q).colimit (Product chain.colimit Q) :=
  isoOfBijective (productCone chain Q).factor fun d =>
    ⟨comparison_injective chain Q d, comparison_surjective chain Q d⟩

theorem productIso_forward_stage (a : stages.Stage) :
    ((productChain chain Q).inclusion a).thenMap (productIso chain Q).forward = stageLeg chain Q a :=
  (productCone chain Q).factor_inclusion a

theorem productIso_backward_stage (a : stages.Stage) :
    (stageLeg chain Q a).thenMap (productIso chain Q).backward = (productChain chain Q).inclusion a :=
  Map.equal_of_apply_eq fun point => (productIso chain Q).backward_forward (((productChain chain Q).inclusion a).apply point)

theorem product_ext {E : Presheaf.{v}} {left right : Map (Product chain.colimit Q) E}
    (reads : ∀ a, (stageLeg chain Q a).thenMap left = (stageLeg chain Q a).thenMap right) : left = right := by
  apply Map.equal_of_apply_eq
  rintro d ⟨carrier, parameter⟩
  obtain ⟨a, value, rfl⟩ := chain.represented carrier
  exact congrArg (fun map => map.apply (value, parameter)) (reads a)

variable {chain Q} {E : Presheaf.{v}}

def readProduct (map : Map (Product chain.colimit Q) E) : Cocone (productChain chain Q) E :=
  ⟨fun a => (stageLeg chain Q a).thenMap map,
    fun step => congrArg (fun leg => leg.thenMap map) (stageLeg_advance chain Q step)⟩

def nameProduct (cone : Cocone (productChain chain Q) E) : Map (Product chain.colimit Q) E :=
  (productIso chain Q).backward.thenMap cone.factor

theorem nameProduct_stage (cone : Cocone (productChain chain Q) E) (a : stages.Stage) :
    (stageLeg chain Q a).thenMap (nameProduct cone) = cone.maps a :=
  (congrArg (fun enter => enter.thenMap cone.factor) (productIso_backward_stage chain Q a)).trans
    (cone.factor_inclusion a)

theorem readProduct_name (cone : Cocone (productChain chain Q) E) : readProduct (nameProduct cone) = cone :=
  Cocone.ext (funext (nameProduct_stage cone))

theorem nameProduct_read (map : Map (Product chain.colimit Q) E) : nameProduct (readProduct map) = map :=
  product_ext chain Q (nameProduct_stage (readProduct map))

section MovingParameters

variable {R : Presheaf.{w}} (change : Map R Q)

def pullParameter (cone : Cocone (productChain chain Q) E) : Cocone (productChain chain R) E where
  maps a := (tensor (Map.identityMap (chain.stage a)) change).thenMap (cone.maps a)
  compatible {_ _} step := congrArg (tensor (Map.identityMap _) change).thenMap (cone.compatible step)

theorem pullParameter_read (map : Map (Product chain.colimit Q) E) :
    pullParameter change (readProduct map) = readProduct ((tensor (Map.identityMap chain.colimit) change).thenMap map) :=
  Cocone.ext rfl

theorem pullParameter_name (cone : Cocone (productChain chain Q) E) :
    nameProduct (pullParameter change cone) = (tensor (Map.identityMap chain.colimit) change).thenMap (nameProduct cone) :=
  product_ext chain R fun a =>
    (nameProduct_stage (pullParameter change cone) a).trans
      (congrArg (tensor (Map.identityMap (chain.stage a)) change).thenMap (nameProduct_stage cone a)).symm

end MovingParameters

section Cubical

/-- An entire rank-`d` map cube, also for mixed universes. This is
    the usual whole mapping cube when the source and target have the
    same universe. -/
abbrev Cube (S : Presheaf.{u}) (E : Presheaf.{v}) (d : Nat) :=
  Map (Product S (representable d)) E

def reindexCube {S : Presheaf.{u}} {d e : Nat} (cube : Cube S E d) (sub : CubeSub d e) : Cube S E e :=
  (tensor (Map.identityMap S) (cubeMap sub)).thenMap cube

def mapping (S : Presheaf.{u}) (E : Presheaf.{v}) : Presheaf.{max u v} where
  At := Cube S E
  restrict := reindexCube
  identity cube :=
    Map.equal_of_apply_eq fun point =>
      congrArg (fun parameter => cube.apply (point.1, parameter))
        (congrArg (fun move => move.apply point.2) (cubeMap_identity _))
  compose cube first next :=
    Map.equal_of_apply_eq fun point =>
      congrArg (fun parameter => cube.apply (point.1, parameter))
        (congrArg (fun move => move.apply point.2) (cubeMap_compose first next)).symm
  congruent := fun {_ _} cube {_ _} same =>
    Map.equal_of_apply_eq fun point =>
      congrArg (fun parameter => cube.apply (point.1, parameter))
        (congrArg (fun move => move.apply point.2) (cubeMap_congruent same))

variable (chain) (E)

abbrev CompatibleCubes (d : Nat) := Cocone (productChain chain (representable d)) E

/-- Every original stage retains its entire map cube. Compatibility
    holds at every old transition before and after external substitution. -/
def compatibleMapping : Presheaf.{max z u v} where
  At := CompatibleCubes chain E
  restrict cone sub := pullParameter (cubeMap sub) cone
  identity cone := Cocone.ext (funext fun a => (mapping (chain.stage a) E).identity (cone.maps a))
  compose cone first next :=
    Cocone.ext (funext fun a => (mapping (chain.stage a) E).compose (cone.maps a) first next)
  congruent := fun {_ _} cone {_ _} same =>
    Cocone.ext (funext fun a => (mapping (chain.stage a) E).congruent (cone.maps a) same)

def stageCubes (a : stages.Stage) : Map (compatibleMapping chain E) (mapping (chain.stage a) E) :=
  ⟨fun cone => cone.maps a, fun _ _ => rfl⟩

theorem stageCubes_advance {a b : stages.Stage} (step : stages.reaches a b) {d : Nat}
    (cone : (compatibleMapping chain E).At d) :
    (tensor (chain.advance step) (Map.identityMap (representable d))).thenMap ((stageCubes chain E b).apply cone) =
      (stageCubes chain E a).apply cone :=
  cone.compatible step

/-- The whole mapping presheaf out of the actual directed colimit is
    the compatible limit of the whole mapping presheaves of its stages. -/
def iso : Iso (mapping chain.colimit E) (compatibleMapping chain E) where
  forward := ⟨readProduct, fun cube sub => pullParameter_read (cubeMap sub) cube⟩
  backward := ⟨nameProduct, fun cone sub => (pullParameter_name (cubeMap sub) cone).symm⟩
  backward_forward := nameProduct_read
  forward_backward := readProduct_name

theorem iso_forward_stage (a : stages.Stage) {d : Nat} (cube : (mapping chain.colimit E).At d) :
    (stageCubes chain E a).apply ((iso chain E).forward.apply cube) =
      (stageLeg chain (representable d) a).thenMap cube := rfl

theorem iso_backward_stage {d : Nat} (cone : (compatibleMapping chain E).At d) (a : stages.Stage) :
    (stageLeg chain (representable d) a).thenMap ((iso chain E).backward.apply cone) =
      (stageCubes chain E a).apply cone :=
  nameProduct_stage cone a

end Cubical
end
end NatCubical.Glue.Sections.SignatureNativeDirectedMappingFamilies
