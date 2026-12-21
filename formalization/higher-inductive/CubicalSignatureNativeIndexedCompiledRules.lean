import CubicalSignatureNativeCompiledAttachmentTower
import CubicalSignatureNativeIndexedGuardedOperations

namespace NatCubical.Glue.Sections.SignatureNativeIndexedCompiledRules

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape Morphism external)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions total projection)
open SignatureNativePrefixGuardedEndpoints (Rule Model)
open SignatureNativePrefixRuleCompilation (guardShape)
open SignatureNativePrefixResolutionDescent (Guard)
open SignatureNativePrefixFiniteCellAttachments (coproduct insert route)
open SignatureNativePrefixRecursiveCellTower (Signature)
open SignatureNativeCompiledAttachmentTower (FirstStageChart rawSeed rawCell rawGuard rawInclusion rawBoundary cellLeg)
open SignatureNativeIndexedGuardedOperations (inputName)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownMappingPaths (paths endpoint applyPaths constant)
open CubicalMaps (Iso)

universe u x y

noncomputable section

variable {I : Type (u+1)}

private def taggedMap {source target : I → Context.{u}} (maps : ∀ i, Map (source i) (target i)) :
    Map (coproduct source) (coproduct target) where
  apply point := ⟨point.1, (maps point.1).apply point.2⟩
  natural point sub := congrArg (Sigma.mk point.1) ((maps point.1).natural point.2 sub)

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : RoofLocalization.Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}

/-- The original tagged arities retain their entire native model motions. -/
def taggedShape (shapes : I → Shape P) : Shape P where
  space X := coproduct (fun i => (shapes i).space X)
  change f := taggedMap fun i => (shapes i).change f
  change_id X := Map.equal_of_apply_eq fun point => congrArg (Sigma.mk point.1)
    (congrArg (fun map => map.apply point.2) ((shapes point.1).change_id X))
  change_comp f g := Map.equal_of_apply_eq fun point => congrArg (Sigma.mk point.1)
    (congrArg (fun map => map.apply point.2) ((shapes point.1).change_comp f g))
  motion f := ⟨fun point => ⟨point.1, ((shapes point.1).motion f).apply point.2⟩,
    fun point sub => congrArg (Sigma.mk point.1) (((shapes point.1).motion f).natural point.2 sub)⟩
  motion_lower f := Map.equal_of_apply_eq fun point => congrArg (Sigma.mk point.1)
    (congrArg (fun map => map.apply point.2) ((shapes point.1).motion_lower f))
  motion_upper f := Map.equal_of_apply_eq fun point => congrArg (Sigma.mk point.1)
    (congrArg (fun map => map.apply point.2) ((shapes point.1).motion_upper f))
  motion_graph f := Map.equal_of_apply_eq fun point => congrArg (Sigma.mk point.1)
    (congrArg (fun map => map.apply point.2) ((shapes point.1).motion_graph f))

def routeMorphism {shapes : I → Shape P} {target : Shape P} (maps : ∀ i, Morphism (shapes i) target) :
    Morphism (taggedShape shapes) target where
  map X := route fun i => (maps i).map X
  natural f := Map.equal_of_apply_eq fun point => congrArg (fun map => map.apply point.2) ((maps point.1).natural f)
  preserves f := Map.equal_of_apply_eq fun point => congrArg (fun map => map.apply point.2) ((maps point.1).preserves f)

variable {D : Shape P} {entry : Endpoint D} {motion : Motions entry}
  (rules : I → Rule entry motion)

abbrev input := taggedShape fun i => (rules i).input
abbrev profiles := coproduct fun i => (rules i).profile

def parameter : Morphism (input rules) (external P (profiles rules)) where
  map X := taggedMap fun i => (rules i).parameter.map X
  natural f := Map.equal_of_apply_eq fun point => congrArg (Sigma.mk point.1)
    (congrArg (fun map => map.apply point.2) ((rules point.1).parameter.natural f))
  preserves f := Map.equal_of_apply_eq fun point => congrArg (Sigma.mk point.1)
    (congrArg (fun map => map.apply point.2) ((rules point.1).parameter.preserves f))

def face : Guard (profiles rules) where
  extent point := (rules point.1).face.extent point.2
  pull point sub := (rules point.1).face.pull point.2 sub
  allows point := (rules point.1).face.allows point.2
  test point sub := (rules point.1).face.test point.2 sub

abbrev guard := guardShape (input rules) (parameter rules) (face rules)

def splitGuard : Morphism (guard rules) (taggedShape fun i => (rules i).guard) where
  map _ := ⟨fun point => ⟨point.val.1, ⟨point.val.2, point.property⟩⟩, fun _ _ => rfl⟩
  natural _ := Map.equal_of_apply_eq fun _ => rfl
  preserves _ := Map.equal_of_apply_eq fun _ => rfl

def guardIso (X : C.Obj) : Iso ((guard rules).space X) (coproduct fun i => (rules i).guard.space X) where
  forward := (splitGuard rules).map X
  backward := ⟨fun point => ⟨⟨point.1, point.2.val⟩, point.2.property⟩, fun _ _ => rfl⟩
  backward_forward _ := rfl
  forward_backward _ := rfl

/-- Merge named compiled rules with one result family. The tagged guard
    uses each original face at the original parameter. -/
def joined : Rule entry motion where
  profile := profiles rules
  input := input rules
  parameter := parameter rules
  face := face rules
  result := routeMorphism fun i => (rules i).result
  boundary := (splitGuard rules).thenMap (routeMorphism fun i => (rules i).boundary)
  describes := Morphism.ext (funext fun X => Map.equal_of_apply_eq fun point =>
    congrArg (fun morphism => (morphism.map X).apply ⟨point.val.2, point.property⟩) ((rules point.val.1).describes))

def inputLabel (i : I) : Morphism ((rules i).input) ((joined rules).input) where
  map X := insert (fun j => (rules j).input.space X) i
  natural _ := Map.equal_of_apply_eq fun _ => rfl
  preserves _ := Map.equal_of_apply_eq fun _ => rfl

def guardLabel (i : I) : Morphism ((rules i).guard) ((joined rules).guard) where
  map X := (insert (fun j => (rules j).guard.space X) i).thenMap (guardIso rules X).backward
  natural _ := Map.equal_of_apply_eq fun _ => rfl
  preserves _ := Map.equal_of_apply_eq fun _ => rfl

theorem label_result (i : I) : (inputLabel rules i).thenMap (joined rules).result = (rules i).result := rfl

theorem label_guard (i : I) : (guardLabel rules i).thenMap (joined rules).includeGuard =
    (rules i).includeGuard.thenMap (inputLabel rules i) := rfl

theorem label_boundary (i : I) : (guardLabel rules i).thenMap (joined rules).boundary = (rules i).boundary := rfl

/-- The original guarded values on one actual earlier native model. -/
structure NamedModel where
  old : C.Obj
  value : ∀ i, Map ((rules i).input.space old) (entry.family old).family.total
  over : ∀ i, (value i).thenMap (entry.family old).family.projection = (rules i).result.map old
  boundary : ∀ i, ((rules i).includeGuard.map old).thenMap (value i) = (rules i).boundary.map old

namespace NamedModel

def name (model : NamedModel rules) : Model (joined rules) where
  old := model.old
  value := route model.value
  over := Map.equal_of_apply_eq fun point => congrArg (fun map => map.apply point.2) (model.over point.1)
  onBoundary := Map.equal_of_apply_eq fun point =>
    congrArg (fun map => map.apply ⟨point.val.2, point.property⟩) (model.boundary point.val.1)

def read (model : Model (joined rules)) : NamedModel rules where
  old := model.old
  value i := ((inputLabel rules i).map model.old).thenMap model.value
  over i := (congrArg ((inputLabel rules i).map model.old).thenMap model.over).trans
    (congrArg (fun morphism => morphism.map model.old) (label_result rules i))
  boundary i := (congrArg (fun morphism => (morphism.map model.old).thenMap model.value) (label_guard rules i).symm).trans
    ((congrArg ((guardLabel rules i).map model.old).thenMap model.onBoundary).trans
      (congrArg (fun morphism => morphism.map model.old) (label_boundary rules i)))

theorem read_name (model : NamedModel rules) : read rules (name rules model) = model := rfl

private theorem model_at {X : C.Obj} {first next : Map ((joined rules).input.space X) (entry.family X).family.total}
    {firstOver : first.thenMap (entry.family X).family.projection = (joined rules).result.map X}
    {nextOver : next.thenMap (entry.family X).family.projection = (joined rules).result.map X}
    {firstBoundary : ((joined rules).includeGuard.map X).thenMap first = (joined rules).boundary.map X}
    {nextBoundary : ((joined rules).includeGuard.map X).thenMap next = (joined rules).boundary.map X}
    (same : first = next) : (⟨X, first, firstOver, firstBoundary⟩ : Model (joined rules)) =
      ⟨X, next, nextOver, nextBoundary⟩ := by
  cases same
  rfl

theorem name_read (model : Model (joined rules)) : name rules (read rules model) = model := by
  have whole : (name rules (read rules model)).value = model.value :=
    Map.equal_of_apply_eq fun ⟨_, _⟩ => rfl
  exact model_at rules whole

/-- Preservation of the actual native model value is precisely the
    original preservation law for each label, with one earlier arrow. -/
theorem preserves_iff (first next : Model (joined rules)) (f : C.Hom first.old next.old) :
    first.value.thenMap (entry.change f).value = ((joined rules).input.change f).thenMap next.value ↔
      ∀ i, ((read rules first).value i).thenMap (entry.change f).value =
        ((rules i).input.change f).thenMap ((read rules next).value i) := by
  constructor
  · intro preserves i
    exact congrArg ((inputLabel rules i).map first.old).thenMap preserves
  · intro preserves
    exact Map.equal_of_apply_eq fun point => congrArg (fun map => map.apply point.2) (preserves point.1)

end NamedModel

private def taggedIso {source target : I → Context.{u}} (component : ∀ i, Iso (source i) (target i)) :
    Iso (coproduct source) (coproduct target) where
  forward := taggedMap fun i => (component i).forward
  backward := taggedMap fun i => (component i).backward
  backward_forward point := congrArg (Sigma.mk point.1) ((component point.1).backward_forward point.2)
  forward_backward point := congrArg (Sigma.mk point.1) ((component point.1).forward_backward point.2)

variable (X : C.Obj) (theories : I → Signature (D.space X))
  (charts : ∀ i, FirstStageChart (rules i) X (theories i))

/-- Independently verified raw first-stage charts combine over the same
    original seed. The comparison reads the actual compiled guard. -/
def firstChart : FirstStageChart (joined rules) X (SignatureNativeIndexedGuardedOperations.signature theories) where
  cells := taggedIso (fun i => (charts i).cells)
  guards := {
    forward := (guardIso rules X).forward.thenMap (taggedIso (fun i => (charts i).guards)).forward
    backward := (taggedIso (fun i => (charts i).guards)).backward.thenMap (guardIso rules X).backward
    backward_forward := fun point =>
      (congrArg (guardIso rules X).backward.apply
        ((taggedIso (fun i => (charts i).guards)).backward_forward ((guardIso rules X).forward.apply point))).trans
        ((guardIso rules X).backward_forward point)
    forward_backward := fun point =>
      (congrArg (taggedIso (fun i => (charts i).guards)).forward.apply
        ((guardIso rules X).forward_backward ((taggedIso (fun i => (charts i).guards)).backward.apply point))).trans
        ((taggedIso (fun i => (charts i).guards)).forward_backward point) }
  result := Map.equal_of_apply_eq fun point => congrArg (fun map => map.apply point.2) (charts point.1).result
  onGuard := Map.equal_of_apply_eq fun point => congrArg (Sigma.mk point.val.1)
    (congrArg (fun map => map.apply ⟨point.val.2, point.property⟩) (charts point.val.1).onGuard)
  onBoundary := Map.equal_of_apply_eq fun point =>
    congrArg (fun map => map.apply ⟨point.val.2, point.property⟩) (charts point.val.1).onBoundary

theorem firstChart_cell (i : I) :
    ((inputLabel rules i).map X).thenMap (firstChart rules X theories charts).cells.forward =
      (charts i).cells.forward.thenMap (inputName theories (rawSeed (entry := entry) X) i).val := rfl

end
end NatCubical.Glue.Sections.SignatureNativeIndexedCompiledRules
