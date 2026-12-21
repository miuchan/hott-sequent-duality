import CubicalSignatureNativeIteratedPathInputExactness
import CubicalSignatureNativePrefixRelativeInputUniformity
import CubicalSignatureNativeVerticalPathTests

namespace NatCubical.Glue.Sections.SignatureNativeIteratedPathInputTests

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape Morphism external projection indices totals)
open SignatureNativePrefixArityLimits (product productProjection)
open SignatureNativePrefixRuleCompilation (arity)
open SignatureNativeGuardedCellFilling (faceContext inclusion)
open SignatureNativeGuardedCellModelsPullbacks (TotalPullback)
open SignatureNativePrefixGuardUniformity (pullback guardUniform)
open SignatureNativePrefixLoopPairLifting (Mono)
open SignatureNativePrefixRelativeMapSpaces (Product tensor fst)
open SignatureNativePathInputRule (ArgumentPart Clock clockGuard)
open SignatureNativePrefixRelativeInputUniformity (identityUniform)
open SignatureNativePrefixTestArities (Tests Rules OldTests DisplayFibration Homotopical Derived relativeIdentity preserves)
open SignatureNativeVerticalPathTests (Laws Signs)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)
open CubicalMaps (Iso)
open BrownDenominators (UniformFillers)

universe u x y

noncomputable section

section ExternalClock

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  (S : Shape P)

private def parts : ArgumentPart.{u} → Shape P
  | .identity => S
  | .clock => external P Clock

abbrev clocked := product (parts S)

private abbrev clock := productProjection (parts S) .clock

abbrev guarded := arity (clocked S) (clock S) clockGuard

private def name {X : C.Obj} {d : Nat} (point : (S.space X).At d) (time : Clock.At d) : ((clocked S).space X).At d
  | .identity => point
  | .clock => time

private def clockIso (X : C.Obj) : Iso ((clocked S).space X) (Product (S.space X) Clock) where
  forward := ⟨fun point => (point .identity, point .clock), fun _ _ => rfl⟩
  backward := ⟨fun point => name S point.1 point.2, fun _ _ => funext fun coord => by cases coord <;> rfl⟩
  backward_forward point := funext fun coord => by cases coord <;> rfl
  forward_backward _ := rfl

private def guardIso (X : C.Obj) : Iso (faceContext ((guarded S).face X)) (Product (S.space X) Signs.{u}) where
  forward := ⟨fun point => (point.val .identity, ⟨point.val .clock, point.property⟩),
    fun _ _ => Prod.ext rfl (Subtype.ext rfl)⟩
  backward := ⟨fun point => ⟨name S point.1 point.2.val, point.2.property⟩,
    fun _ _ => Subtype.ext (funext fun coord => by cases coord <;> rfl)⟩
  backward_forward point := Subtype.ext (funext fun coord => by cases coord <;> rfl)
  forward_backward _ := rfl

variable {X Y : C.Obj} (f : C.Hom X Y)

/-- A chosen uniform operation is stable under product with arbitrary
    unchanged external data. This is the literal pullback along the first projection. -/
def fixedProductUniform {A D : Context.{u}} {move : Map A D} (K : Context.{u})
    (uniform : UniformFillers (over := move) Cofibrations.original) :
    UniformFillers (over := tensor move (Map.identityMap K)) Cofibrations.original := by
  let project := fst D K
  let pull := move.pullbackProjection project
  let into : Map (Product A K) (move.pullback project) :=
    ⟨fun point => ⟨((move.apply point.1, point.2), point.1), rfl⟩,
      fun point sub => Subtype.ext (Prod.ext (Prod.ext (move.natural point.1 sub) rfl) rfl)⟩
  let back : Map (move.pullback project) (Product A K) := ⟨fun point => (point.val.2, point.val.1.2), fun _ _ => rfl⟩
  exact UniformFillers.retract (larger := pull) {
    intoDomain := into
    backDomain := back
    intoBase := Map.identityMap _
    backBase := Map.identityMap _
    intoSquare _ := rfl
    backSquare point := Prod.ext point.property rfl
    domainCancel _ := rfl
    baseCancel _ := rfl } (uniform.pullback project)

/-- Clocking the identity arguments preserves the already constructed
    chosen lifts on the original argument map. -/
def clockUniform (uniform : UniformFillers (over := S.change f) Cofibrations.original) :
    UniformFillers (over := (clocked S).change f) Cofibrations.original :=
  UniformFillers.retract (larger := tensor (S.change f) (Map.identityMap Clock)) {
    intoDomain := (clockIso S X).forward
    backDomain := (clockIso S X).backward
    intoBase := (clockIso S Y).forward
    backBase := (clockIso S Y).backward
    intoSquare _ := rfl
    backSquare _ := funext fun coord => by cases coord <;> rfl
    domainCancel := (clockIso S X).backward_forward
    baseCancel := (clockIso S Y).backward_forward }
    (fixedProductUniform Clock uniform)

theorem clock_mono (mono : Mono (S.change f)) : Mono ((clocked S).change f) := by
  intro d before after same
  funext coord
  cases coord with
  | identity => exact mono d (congrFun same .identity)
  | clock => exact congrFun same .clock

theorem guard_mono : Mono (inclusion ((guarded S).face X)) := fun _ _ _ same => Subtype.ext same

theorem guard_change_mono (mono : Mono (S.change f)) : Mono ((guarded S).guardMap f) :=
  fun d _ _ same => Subtype.ext (clock_mono S f mono d (congrArg Subtype.val same))

def guard_cartesian : TotalPullback (inclusion ((guarded S).face Y)) ((guarded S).change f)
    ((guarded S).guardMap f) (inclusion ((guarded S).face X)) := pullback (guarded S) f

variable {test : Tests.{u}} (laws : Laws test)

include laws in
theorem clock_weak (weak : test.weak (S.change f)) : test.weak ((clocked S).change f) :=
  laws.charts _ _ (clockIso S X) (clockIso S Y) (Map.equal_of_apply_eq fun _ => rfl)
    (laws.fixedProduct _ Clock weak)

include laws in
theorem guard_weak (weak : test.weak (S.change f)) : test.weak ((guarded S).guardMap f) :=
  laws.charts _ _ (guardIso S X) (guardIso S Y) (Map.equal_of_apply_eq fun _ => rfl)
    (laws.fixedProduct _ Signs weak)

end ExternalClock

section Iterated

open SignatureNativeIteratedPathInput (previousRule previousPaths previousInput previousIndex previousValue loopInput rule)
open SignatureNativeGuardedCellModels (Model Arrow)
open SignatureNativeDependentSorts (Marked matchingMap)

variable {B : Context.{u}} {X Y : Model (previousRule B)} (f : Arrow X Y)

private theorem typed (_side : Bool) : (previousValue B).thenMap (projection (previousPaths B)) = previousIndex B := rfl

/-- At a marked native comparison, lift the actual loop over the chosen
    previous constructor with its whole index and signed endpoints fixed. -/
def loopUniform (previous : UniformFillers (over := (previousRule B).arity.change f.old) Cofibrations.original)
    (matching : UniformFillers (over := matchingMap f.old) Cofibrations.original) :
    UniformFillers (over := (loopInput B).change f) Cofibrations.original :=
  identityUniform (projection (previousPaths B)) f (previousIndex B) (fun _ => previousValue B)
    typed previous matching

def arityUniform (previous : UniformFillers (over := (previousRule B).arity.change f.old) Cofibrations.original)
    (matching : UniformFillers (over := matchingMap f.old) Cofibrations.original) :
    UniformFillers (over := ((rule B).arity.change f)) Cofibrations.original :=
  clockUniform (loopInput B) f (loopUniform f previous matching)

def boundaryUniform (previous : UniformFillers (over := (previousRule B).arity.change f.old) Cofibrations.original)
    (matching : UniformFillers (over := matchingMap f.old) Cofibrations.original) :
    UniformFillers (over := ((rule B).arity.guardMap f)) Cofibrations.original :=
  guardUniform (rule B).arity f (arityUniform f previous matching)

/-- The relative loop input keeps its original argument and whole proof.
    Injectivity in both is enough, with no separate condition on the index. -/
theorem loop_mono (previous : Mono ((previousRule B).arity.change f.old))
    (total : Mono f.old.total.value) : Mono ((loopInput B).change f) :=
  fun d _ _ same => Subtype.ext (Prod.ext (previous d (congrArg (fun point => point.val.1) same))
    (total (d+1) (congrArg (fun point => point.val.2) same)))

variable {test : Tests.{u}} (laws : Laws test) {old : OldTests (C := SignatureNativeGuardedCellModels.category (previousRule B))}
  (rules : Rules test (previousPaths B)) (display : DisplayFibration test (projection (previousPaths B)))
  (weakIndex : Homotopical test old (indices (previousPaths B))) (weakTotal : Homotopical test old (totals (previousPaths B)))

include rules display weakIndex weakTotal in
/-- Test weak equivalence of the recursively varying loop is computed
    by the actual relative endpoint corner, under the usual relative
    test-fibrancy of the sort and earlier arity. -/
theorem loop_weak (previous : Homotopical test old (previousInput B)) : Homotopical test old (loopInput B) :=
  preserves rules weakIndex weakTotal
    (relativeIdentity rules (projection (previousPaths B)) (previousIndex B) (fun _ => previousValue B)
      typed display (.interpreted previous) .total .index)

include laws rules display weakIndex weakTotal in
/-- Exact one-round preservation on both actual attaching maps.
    The given earlier weak class can be instantiated at test trivial
    cofibrations wherever the relative corner computes the derived one. -/
theorem trivial_cof_preserved (accepted : old f)
    (previousWeak : Homotopical test old (previousInput B))
    (previousMono : Mono ((previousRule B).arity.change f.old)) (totalMono : Mono f.old.total.value) :
    (Mono ((rule B).arity.change f) ∧ test.weak ((rule B).arity.change f)) ∧
      (Mono ((rule B).arity.guardMap f) ∧ test.weak ((rule B).arity.guardMap f)) := by
  have weak := loop_weak rules display weakIndex weakTotal previousWeak f accepted
  have mono := loop_mono f previousMono totalMono
  exact ⟨⟨clock_mono (loopInput B) f mono, clock_weak (loopInput B) f laws weak⟩,
    ⟨guard_change_mono (loopInput B) f mono, guard_weak (loopInput B) f laws weak⟩⟩

end Iterated
end
end NatCubical.Glue.Sections.SignatureNativeIteratedPathInputTests
