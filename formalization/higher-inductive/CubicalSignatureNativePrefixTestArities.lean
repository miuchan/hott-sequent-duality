import CubicalSignatureNativePrefixExactExpressions
import CubicalSignatureNativePrefixRelativeIdentityRequests

namespace NatCubical.Glue.Sections.SignatureNativePrefixTestArities

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape Morphism indices totals external)
open SignatureNativePrefixArityLimits (pathShape product pullback)
open SignatureNativePrefixRuleCompilation (guardShape)
open SignatureNativePrefixTables (tabulate)
open SignatureNativePrefixRelativeIdentityRequests (Requests projectEnds baseEnds observe into toNative into_from from_into)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Functor)

universe u x y

noncomputable section

/-- Relative fibrations, fibrant objects and weak equivalences of the
    ambient presheaf model. They concern the original evaluated maps. -/
structure Tests where
  weak : ∀ {A D : Context.{u}}, Map A D → Prop
  relative : ∀ {A D : Context.{u}}, Map A D → Prop
  fibrant : Context.{u} → Prop

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}

abbrev OldTests := ∀ {X Y : C.Obj}, C.Hom X Y → Prop

def Homotopical (test : Tests.{u}) (old : OldTests (C := C)) (S : Shape P) : Prop :=
  ∀ {X Y : C.Obj} (f : C.Hom X Y), old f → test.weak (S.change f)

/-- The objectwise representative of a displayed map is test fibrant in its slice. -/
def DisplayFibration (test : Tests.{u}) {A D : Shape P} (over : Morphism A D) : Prop :=
  ∀ X, test.relative (over.map X)

abbrev double (S : Shape P) := product (fun _ : ULift.{u} Bool => S)

variable (test : Tests.{u})

/-- Model-category rules used by the evaluated arity recursion. In the
    cartesian test model these come from the interval contraction, right
    properness, the slice adjunctions, and the joint endpoint corner. -/
structure Rules (P : Paths carrier) where
  fixed : ∀ {X Y : C.Obj} (f : C.Hom X Y) (K : Context.{u}), test.weak ((external P K).change f)
  paths : ∀ {X Y : C.Obj} (f : C.Hom X Y) (S : Shape P), test.weak (S.change f) →
    test.weak ((pathShape S).change f)
  pair : ∀ {X Y : C.Obj} (f : C.Hom X Y) (S : Shape P), test.weak (S.change f) →
    test.weak ((double S).change f)
  products : ∀ {X Y : C.Obj} (f : C.Hom X Y) {J : Type u} (part : J → Shape P),
    (∀ j, test.fibrant ((part j).space X)) → (∀ j, test.fibrant ((part j).space Y)) →
    (∀ j, test.weak ((part j).change f)) → test.weak ((product part).change f)
  compatible : ∀ {X Y : C.Obj} (f : C.Hom X Y) {L R D : Shape P} (a : Morphism L D) (b : Morphism R D),
    DisplayFibration test a ∨ DisplayFibration test b → test.weak (L.change f) → test.weak (R.change f) →
    test.weak (D.change f) → test.weak ((pullback a b).change f)
  table : ∀ {X Y : C.Obj} (f : C.Hom X Y) {S : Shape P} {Q K : Context.{u}} (q : Map Q K)
    (coordinate : Morphism S (external P Q)), DisplayFibration test coordinate → test.weak (S.change f) →
    test.weak ((tabulate q coordinate).change f)
  guard : ∀ {X Y : C.Obj} (f : C.Hom X Y) {S : Shape P} {K : Context.{u}}
    (parameter : Morphism S (external P K)) (face : CofibrantParameterFace Cofibrations.original K),
    DisplayFibration test parameter → test.weak (S.change f) → test.weak ((guardShape S parameter face).change f)
  transport : ∀ {X Y : C.Obj} (f : C.Hom X Y) {A D : Shape P} (a : Morphism A D) (b : Morphism D A),
    a.thenMap b = Morphism.id A → b.thenMap a = Morphism.id D →
    test.weak (D.change f) → test.weak (A.change f)
  pairProjection : ∀ {E I : Shape P} (over : Morphism E I), DisplayFibration test over → DisplayFibration test (projectEnds over)
  endpointCorner : ∀ {E I : Shape P} (over : Morphism E I), DisplayFibration test over → DisplayFibration test (observe over)

variable {test} (rules : Rules test P) (old : OldTests (C := C))
  (index : Homotopical test old (indices P)) (total : Homotopical test old (totals P))

/-- A derived arity tracks where the literal cones compute the homotopical
    operations. Interpreted earlier fields can be supplied with their test proof. -/
inductive Derived (test : Tests.{u}) (P : Paths carrier) (old : OldTests (C := C)) :
    Shape P → Type (max (u+2) x y) where
  | index : Derived test P old (indices P)
  | total : Derived test P old (totals P)
  | interpreted {S : Shape P} : Homotopical test old S → Derived test P old S
  | fixed (K : Context.{u}) : Derived test P old (external P K)
  | paths {S : Shape P} : Derived test P old S → Derived test P old (pathShape S)
  | pair {S : Shape P} : Derived test P old S → Derived test P old (double S)
  | products {J : Type u} (part : J → Shape P) :
      (∀ X j, test.fibrant ((part j).space X)) → (∀ j, Derived test P old (part j)) →
      Derived test P old (product part)
  | compatible {L R D : Shape P} (a : Morphism L D) (b : Morphism R D) :
      (DisplayFibration test a ∨ DisplayFibration test b) → Derived test P old L → Derived test P old R →
      Derived test P old D → Derived test P old (pullback a b)
  | table {S : Shape P} {Q K : Context.{u}} (q : Map Q K) (coordinate : Morphism S (external P Q)) :
      DisplayFibration test coordinate → Derived test P old S → Derived test P old (tabulate q coordinate)
  | guard {S : Shape P} {K : Context.{u}} (parameter : Morphism S (external P K))
      (face : CofibrantParameterFace Cofibrations.original K) :
      DisplayFibration test parameter → Derived test P old S → Derived test P old (guardShape S parameter face)
  | transport {A D : Shape P} (a : Morphism A D) (b : Morphism D A) :
      a.thenMap b = Morphism.id A → b.thenMap a = Morphism.id D → Derived test P old D → Derived test P old A

variable {old}

include rules index total in
/-- Compute the preservation proof by recursion on the actual arity,
    retaining the evaluated maps of the original compiler. -/
theorem preserves : {S : Shape P} → Derived test P old S → Homotopical test old S
  | _, .index => index
  | _, .total => total
  | _, .interpreted known => known
  | _, .fixed K => fun f _ => rules.fixed f K
  | _, .paths (S := S) body => fun f w => rules.paths f S (preserves body f w)
  | _, .pair (S := S) body => fun f w => rules.pair f S (preserves body f w)
  | _, .products part fibrant body => fun f w =>
      rules.products f part (fibrant _) (fibrant _) (fun j => preserves (body j) f w)
  | _, .compatible a b corner first second common => fun f w =>
      rules.compatible f a b corner (preserves first f w) (preserves second f w) (preserves common f w)
  | _, .table q coordinate localFib body => fun f w => rules.table f q coordinate localFib (preserves body f w)
  | _, .guard coordinate face localFib body => fun f w => rules.guard f coordinate face localFib (preserves body f w)
  | _, .transport a b left right body => fun f w => rules.transport f a b left right (preserves body f w)

/-- The correct identity corner has two dependent matches, with the
    projected endpoint values on the original whole base line. -/
def relativeIdentity {S E I : Shape P} (over : Morphism E I) (base : Morphism S I)
    (ends : Bool → Morphism S E) (typed : ∀ side, (ends side).thenMap over = base)
    (display : DisplayFibration test over) (parameters : Derived test P old S)
    (values : Derived test P old E) (indices : Derived test P old I) :
    Derived test P old (SignatureNativePrefixIdentityInputs.identityArity over base ends) :=
  .transport (into over base ends typed) (toNative over base ends typed)
    (into_from over base ends typed) (from_into over base ends typed)
    (.compatible (SignatureNativePrefixRelativeIdentityRequests.prescribed over base ends typed) (observe over)
      (.inr (rules.endpointCorner over display)) parameters (.paths values)
      (.compatible (projectEnds over) (baseEnds I) (.inl (rules.pairProjection over display))
        (.pair values) (.paths indices) (.pair indices)))

end
end NatCubical.Glue.Sections.SignatureNativePrefixTestArities
