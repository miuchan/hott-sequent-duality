import CubicalSignatureNativePrefixPathCompatibility
import CubicalSignatureNativePrefixTestArities

namespace NatCubical.Glue.Sections.SignatureNativePrefixPathCompatibilityTests

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape Morphism)
open SignatureNativePrefixArityLimits (pullback)
open SignatureNativePrefixPathCompatibility
  (parts operands request observe withPath includeStrict choiceIso includeStrict_reads withPathUniform)
open SignatureNativeRightPathDeformation
  (rectify strictMotion strictMotion_lower strictMotion_upper coherentMotion coherentMotion_lower coherentMotion_upper
   changeStrict changeCoherent change_rectify Choice)
open SignatureNativePrefixTestArities (Tests Rules OldTests DisplayFibration Homotopical)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)
open BrownDenominators (UniformFillers)
open BrownMappingPaths (paths endpoint applyPaths)

universe u x y

noncomputable section

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  {L R D : Shape P} (l : Morphism L D) (r : Morphism R D)

section Deformation

variable (X : C.Obj) (chosen : Kan Cofibrations.original (r.map X))

/-- Straighten the actual right operand along the complete common path.
    Its left operand stays exactly where it was. -/
def strictify : Map ((withPath l r).space X) ((pullback l r).space X) :=
  (choiceIso l r X).forward.thenMap (rectify (r.map X) (l.map X) chosen)

theorem strictify_left {d : Nat} (point : ((withPath l r).space X).At d) :
    ((strictify l r X chosen).apply point).val.1 = point.val.1 ⟨true⟩ := rfl

def strictHomotopy : Map ((pullback l r).space X) (paths ((pullback l r).space X)) :=
  strictMotion (r.map X) (l.map X) chosen

theorem strictHomotopy_lower :
    (strictHomotopy l r X chosen).thenMap (endpoint _ false) = Map.identityMap _ :=
  strictMotion_lower (r.map X) (l.map X) chosen

theorem strictHomotopy_upper :
    (strictHomotopy l r X chosen).thenMap (endpoint _ true) =
      ((includeStrict l r).map X).thenMap (strictify l r X chosen) :=
  (strictMotion_upper (r.map X) (l.map X) chosen).trans
    (congrArg (fun map => map.thenMap (rectify (r.map X) (l.map X) chosen)) (includeStrict_reads l r X).symm)

def witnessHomotopy : Map ((withPath l r).space X) (paths ((withPath l r).space X)) :=
  ((choiceIso l r X).forward.thenMap (coherentMotion (r.map X) (l.map X) chosen)).thenMap
    (applyPaths (choiceIso l r X).backward)

/-- The chosen whole homotopy starts at the original path-compatible pair. -/
theorem witnessHomotopy_lower :
    (witnessHomotopy l r X chosen).thenMap (endpoint _ false) = Map.identityMap _ := by
  apply Map.equal_of_apply_eq
  intro d point
  let chart := choiceIso l r X
  exact (chart.backward.natural ((coherentMotion (r.map X) (l.map X) chosen).apply (chart.forward.apply point))
    (CubeSub.close false)).trans
    ((congrArg chart.backward.apply (congrArg (fun map => map.apply (chart.forward.apply point))
      (coherentMotion_lower (r.map X) (l.map X) chosen))).trans (chart.backward_forward point))

/-- The other sign is the actual strictified pair with its constant witness. -/
theorem witnessHomotopy_upper :
    (witnessHomotopy l r X chosen).thenMap (endpoint _ true) =
      (strictify l r X chosen).thenMap ((includeStrict l r).map X) := by
  apply Map.equal_of_apply_eq
  intro d point
  let chart := choiceIso l r X
  let read := chart.forward.apply point
  let result := (strictify l r X chosen).apply point
  have included := congrArg (fun map => map.apply result) (includeStrict_reads l r X)
  exact (chart.backward.natural ((coherentMotion (r.map X) (l.map X) chosen).apply read) (CubeSub.close true)).trans
    ((congrArg chart.backward.apply ((congrArg (fun map => map.apply read)
      (coherentMotion_upper (r.map X) (l.map X) chosen)).trans included.symm)).trans
      (chart.backward_forward (((includeStrict l r).map X).apply result)))

end Deformation

section NaturalRectification

variable {X Y : C.Obj} (f : C.Hom X Y)

def rightChange : FamilyMap (r.map X) (r.map Y) (D.change f) where
  value := R.change f
  over point := (congrArg (fun map => map.apply point) (r.natural f)).symm

theorem read_change : ((withPath l r).change f).thenMap (choiceIso l r Y).forward =
    (choiceIso l r X).forward.thenMap (changeCoherent (r.map X) (l.map X) (rightChange r f) (L.change f) (l.natural f)) :=
  Map.equal_of_apply_eq fun _ => Choice.ext _ _ rfl rfl rfl

/-- If the chosen relative Kan operations commute with the reached arrow,
    rectification commutes with the literal strict and whole-witness changes. -/
theorem strictify_natural (old : Kan Cofibrations.original (r.map X)) (next : Kan Cofibrations.original (r.map Y))
    (preserved : (rightChange r f).Preserves old next) :
    (strictify l r X old).thenMap ((pullback l r).change f) = ((withPath l r).change f).thenMap (strictify l r Y next) := by
  have strictReads : (pullback l r).change f = changeStrict (r.map X) (l.map X)
      (rightChange r f) (L.change f) (l.natural f) := Map.equal_of_apply_eq fun _ => Subtype.ext rfl
  exact (congrArg (strictify l r X old).thenMap strictReads).trans
    ((congrArg (choiceIso l r X).forward.thenMap
      (change_rectify (r.map X) (l.map X) old (rightChange r f) (L.change f) (l.natural f) next preserved)).trans
        (congrArg (fun map => map.thenMap (rectify (r.map Y) (l.map Y) next)) (read_change l r f).symm))

end NaturalRectification

/-- Standard ambient implications used to interpret the actual cubical
    homotopies and original-face marks in the test localization. -/
structure Laws (test : Tests.{u}) where
  compose : ∀ {A D F : Context.{u}} (first : Map A D) (next : Map D F),
    test.weak first → test.weak next → test.weak (first.thenMap next)
  cancelRight : ∀ {A D F : Context.{u}} (first : Map A D) (next : Map D F),
    test.weak next → test.weak (first.thenMap next) → test.weak first
  homotopyEquivalence : ∀ {A D : Context.{u}} (forward : Map A D) (back : Map D A)
    (atSource : Map A (paths A)) (atTarget : Map D (paths D)),
    atSource.thenMap (endpoint A false) = Map.identityMap A →
    atSource.thenMap (endpoint A true) = forward.thenMap back →
    atTarget.thenMap (endpoint D false) = Map.identityMap D →
    atTarget.thenMap (endpoint D true) = back.thenMap forward → test.weak forward
  uniformWeak : ∀ {A D : Context.{u}} (move : Map A D),
    UniformFillers (over := move) Cofibrations.original → test.weak move

section Test

variable {test : Tests.{u}} (laws : Laws test)

include laws in
theorem inclusion_weak (X : C.Obj) (chosen : Kan Cofibrations.original (r.map X)) :
    test.weak ((includeStrict l r).map X) :=
  laws.homotopyEquivalence _ (strictify l r X chosen) (strictHomotopy l r X chosen) (witnessHomotopy l r X chosen)
    (strictHomotopy_lower l r X chosen) (strictHomotopy_upper l r X chosen)
    (witnessHomotopy_lower l r X chosen) (witnessHomotopy_upper l r X chosen)

variable {X Y : C.Obj} (f : C.Hom X Y)

include laws in
/-- Only objectwise right Kan operations are needed for the test weak
    equivalence. They may be chosen independently at the two objects. -/
theorem strict_weak_of_path (old : Kan Cofibrations.original (r.map X)) (next : Kan Cofibrations.original (r.map Y))
    (coherentWeak : test.weak ((withPath l r).change f)) : test.weak ((pullback l r).change f) :=
  laws.cancelRight _ _ (inclusion_weak l r laws Y next)
    (((includeStrict l r).natural f) ▸ laws.compose _ _ (inclusion_weak l r laws X old) coherentWeak)

include laws in
/-- Native marks on the two actual operand maps and the common coordinate
    imply the strict test result when one expression is locally Kan. -/
theorem strict_weak_of_marked (old : Kan Cofibrations.original (r.map X)) (next : Kan Cofibrations.original (r.map Y))
    (leftInput : UniformFillers (over := L.change f) Cofibrations.original)
    (rightInput : UniformFillers (over := R.change f) Cofibrations.original)
    (common : UniformFillers (over := D.change f) Cofibrations.original) : test.weak ((pullback l r).change f) :=
  strict_weak_of_path l r laws f old next (laws.uniformWeak _ (withPathUniform l r f leftInput rightInput common))

end Test

section Homotopical

variable {test : Tests.{u}} {old : OldTests (C := C)} (rules : Rules test P)
  (leftFib : ∀ X, test.fibrant (L.space X)) (rightFib : ∀ X, test.fibrant (R.space X))
  (observation : DisplayFibration test (observe D))

include rules leftFib rightFib observation in
/-- A pointwise test-fibrant common endpoint observation also computes
    the path-compatible homotopy pullback for ordinary test weak maps. -/
theorem path_homotopical (left : Homotopical test old L) (right : Homotopical test old R)
    (common : Homotopical test old D) : Homotopical test old (withPath l r) := by
  intro X Y f known
  have operandsWeak : test.weak ((operands L R).change f) :=
    rules.products f (parts L R) (fun | ⟨false⟩ => rightFib X | ⟨true⟩ => leftFib X)
      (fun | ⟨false⟩ => rightFib Y | ⟨true⟩ => leftFib Y)
      (fun | ⟨false⟩ => right f known | ⟨true⟩ => left f known)
  exact rules.compatible f (request l r) (observe D) (.inr observation) operandsWeak
    (rules.paths f D (common f known)) (rules.pair f D (common f known))


include rules leftFib rightFib observation in
/-- The three structural weak-equivalence tests and objectwise Kan on
    the selected right expression give the strict compatibility test. -/
theorem strict_homotopical (laws : Laws test) (rightKan : ∀ X, Kan Cofibrations.original (r.map X))
    (left : Homotopical test old L) (right : Homotopical test old R) (common : Homotopical test old D) :
    Homotopical test old (pullback l r) :=
  fun f known => strict_weak_of_path l r laws f (rightKan _) (rightKan _)
    (path_homotopical l r rules leftFib rightFib observation left right common f known)

end Homotopical
end
end NatCubical.Glue.Sections.SignatureNativePrefixPathCompatibilityTests
