import CubicalSignatureNativePrefixRuleCompilation
import CubicalSignatureNativeGuardedCellModelsPullbacks

namespace NatCubical.Glue.Sections.SignatureNativePrefixGuardUniformity

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeGuardedCellModels (Arity)
open SignatureNativeGuardedCellFilling (faceContext inclusion)
open SignatureNativeGuardedCellModelsPullbacks (TotalPullback)
open SignatureNativePrefixExpressions (Shape Morphism external)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixRuleCompilation (guardShape)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)
open CubicalMaps (Iso)
open BrownDenominators (UniformFillers)

universe u x y

section Guard

variable {C : SortCategory.{x,y}} (arity : Arity.{u,x,y} C)
  {X Y : C.Obj} (f : C.Hom X Y)

abbrev Literal := (arity.change f).pullback (inclusion (arity.face Y))

private theorem recover_face {d : Nat} (point : (Literal arity f).At d) :
    (arity.face X).Holds point.val.2 := by
  change ((arity.face X).extent point.val.2).holds (CubeSub.identity : CubeSub d d)
  rw [← arity.face_change f point.val.2, point.property]
  exact point.val.1.property

/-- The actual source guard is the literal pullback of the target guard
    along the original arity map. -/
def guardIso : Iso (faceContext (arity.face X)) (Literal arity f) where
  forward := ⟨fun point => ⟨((arity.guardMap f).apply point, point.val), rfl⟩,
    fun point sub => Subtype.ext (Prod.ext ((arity.guardMap f).natural point sub) rfl)⟩
  backward := ⟨fun point => ⟨point.val.2, recover_face arity f point⟩, fun _ _ => Subtype.ext rfl⟩
  backward_forward _ := rfl
  forward_backward point := Subtype.ext (Prod.ext (Subtype.ext point.property) rfl)

theorem forward_guard :
    (guardIso arity f).forward.thenMap ((arity.change f).pullbackProjection (inclusion (arity.face Y))) =
      arity.guardMap f := rfl

theorem forward_input :
    (guardIso arity f).forward.thenMap ((arity.change f).pullbackForget (inclusion (arity.face Y))) =
      inclusion (arity.face X) := rfl

theorem backward_guard :
    (guardIso arity f).backward.thenMap (arity.guardMap f) =
      (arity.change f).pullbackProjection (inclusion (arity.face Y)) :=
  Map.equal_of_apply_eq fun point => Subtype.ext point.property

/-- Exact presheaf universality of the restriction square, at arbitrary probes. -/
def pullback : TotalPullback (inclusion (arity.face Y)) (arity.change f)
    (arity.guardMap f) (inclusion (arity.face X)) where
  square := arity.guardMap_inclusion f
  unpack := (guardIso arity f).backward
  unpack_left := backward_guard arity f
  unpack_right := rfl
  unpack_pair := (guardIso arity f).backward_forward

/-- The original chosen uniform lifts restrict to the guard, including
    their naturality for arbitrary cubical substitutions. -/
def guardUniform {cof : Cofibrations}
    (uniform : UniformFillers (over := arity.change f) cof) :
    UniformFillers (over := arity.guardMap f) cof :=
  UniformFillers.retract (larger := (arity.change f).pullbackProjection (inclusion (arity.face Y))) {
    intoDomain := (guardIso arity f).forward
    backDomain := (guardIso arity f).backward
    intoBase := Map.identityMap _
    backBase := Map.identityMap _
    intoSquare _ := rfl
    backSquare point := Subtype.ext point.property
    domainCancel := (guardIso arity f).backward_forward
    baseCancel _ := rfl }
    (uniform.pullback (inclusion (arity.face Y)))

def guardKan {cof : Cofibrations} (chosen : Kan cof (arity.change f)) :
    Kan cof (arity.guardMap f) :=
  (guardIso arity f).readKan (arity.guardMap f)
    (cast (congrArg (Kan cof) (backward_guard arity f).symm)
      (chosen.baseChange (inclusion (arity.face Y))))

end Guard

section Evaluated

variable {B K : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  (input : Shape P) (parameter : Morphism input (external P K))
  (face : CofibrantParameterFace Cofibrations.original K)
  {X Y : C.Obj} (f : C.Hom X Y)

/-- The native compiled guard uses the original arity lifts at the same
    external parameter, over its actual restricted input map. -/
def shapeUniform {cof : Cofibrations} (uniform : UniformFillers (over := input.change f) cof) :
    UniformFillers (over := (guardShape input parameter face).change f) cof :=
  guardUniform (SignatureNativePrefixRuleCompilation.arity input parameter face) f uniform

end Evaluated

end NatCubical.Glue.Sections.SignatureNativePrefixGuardUniformity
