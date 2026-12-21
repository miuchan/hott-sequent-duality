import CubicalSignatureNativeCompactPiPathEquivalence
import CubicalSignatureAlgebraMapCubes

namespace NatCubical.Glue.Sections.SignatureNativeCompactPiCubeEquivalence

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureAlgebraMapCubes (Parameters forget time)
open SignatureNativeCompactPiPathAssembly (Arguments argument abstract abstract_projects
  abstract_evaluation atArgument atArgument_projects)
open SignatureNativeCompactPiPathEquivalence (atArgument_abstract atArgument_pre VerticalBody VerticalProduct
  evaluate_assemble evaluate_readPath timed_over)
open SignatureNativePiClockComparison (evaluate evaluate_post)
open SignatureNativeCompactPiPathAssembly (evaluate_constant)
open SmallDisplayedProducts (fibrant)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open CubicalMaps (Iso)

universe u v

noncomputable section

/-- Rank-k maps over a base which ignores the whole k-clock block. -/
abbrev Fixed {A B E : Context.{u}} (project : Map E B) (base : Map A B) (rank : Nat) :=
  { value : Map (Parameters A rank) E // value.thenMap project = (forget A rank).thenMap base }

namespace Fixed

variable {A B E : Context.{u}} {project : Map E B} {base : Map A B}

def restrict {rank degree : Nat} (value : Fixed project base rank) (sub : CubeSub rank degree) :
    Fixed project base degree :=
  ⟨(time A sub).thenMap value.val, congrArg (time A sub).thenMap value.property⟩

theorem restrict_identity {rank : Nat} (value : Fixed project base rank) :
    restrict value CubeSub.identity = value := by
  apply Subtype.ext
  apply Map.equal_of_apply_eq
  intro d point
  exact congrArg value.val.apply (Prod.ext rfl (congrArg (fun move => move.apply point.2) (cubeMap_identity rank)))

theorem restrict_compose {d e f : Nat} (value : Fixed project base d)
    (first : CubeSub d e) (next : CubeSub e f) :
    restrict (restrict value first) next = restrict value (first.thenDo next) := by
  apply Subtype.ext
  apply Map.equal_of_apply_eq
  intro rank point
  exact congrArg value.val.apply (Prod.ext rfl
    (congrArg (fun move => move.apply point.2) (cubeMap_compose first next)).symm)

theorem restrict_congruent {d e : Nat} (value : Fixed project base d)
    {first next : CubeSub d e} (same : CubeEquivalent first next) :
    restrict value first = restrict value next := by
  apply Subtype.ext
  apply Map.equal_of_apply_eq
  intro rank point
  exact congrArg value.val.apply (Prod.ext rfl (congrArg (fun move => move.apply point.2) (cubeMap_congruent same)))

def cubes (project : Map E B) (base : Map A B) : Presheaf.{u+1} where
  At := Fixed project base
  restrict := restrict
  identity := restrict_identity
  compose := restrict_compose
  congruent := restrict_congruent

end Fixed

variable {S D : Context.{u}} {V : Fibrant.{u+1,u} D} {Y : Fibrant.{u+1,u} V.family.total}
  (base : Map S D)

abbrev clockBase (rank : Nat) := (forget S rank).thenMap base

/-- Exchange the whole clock block and the actual argument, keeping
    the identical dependent pullback equation. -/
def clockChart (rank : Nat) :
    Iso (Parameters (Arguments (V := V) base) rank) (Arguments (V := V) (clockBase base rank)) where
  forward := ⟨fun point => ⟨((point.1.val.1, point.2), point.1.val.2), point.1.property⟩, fun _ _ => rfl⟩
  backward := ⟨fun point => (⟨(point.val.1.1, point.val.2), point.property⟩, point.val.1.2), fun _ _ => rfl⟩
  backward_forward _ := rfl
  forward_backward _ := rfl

abbrev BodyCube (Y : Fibrant.{u+1,u} V.family.total) :=
  Fixed Y.family.projection (argument (V := V) base)

abbrev ProductCube (Y : Fibrant.{u+1,u} V.family.total) :=
  Fixed (fibrant V Y).family.projection base

abbrev bodyCubes (Y : Fibrant.{u+1,u} V.family.total) :=
  Fixed.cubes Y.family.projection (argument (V := V) base)

abbrev productCubes (Y : Fibrant.{u+1,u} V.family.total) :=
  Fixed.cubes (fibrant V Y).family.projection base

/-- Regard a cube of body sections as an opened body with the whole
    clock block carried by the base. -/
def openedBody {k : Nat} (body : BodyCube base Y k) :
    Map (Arguments (V := V) (clockBase base k)) Y.family.total :=
  (clockChart (V := V) base k).backward.thenMap body.val

theorem openedBody_projects {k : Nat} (body : BodyCube base Y k) :
    (openedBody base body).thenMap Y.family.projection = argument (V := V) (clockBase base k) :=
  congrArg (clockChart (V := V) base k).backward.thenMap body.property

def toProduct {k : Nat} (body : BodyCube base Y k) : ProductCube base Y k :=
  ⟨abstract (clockBase base k) (openedBody base body) (openedBody_projects base body),
    abstract_projects (clockBase base k) (openedBody base body) (openedBody_projects base body)⟩

def toBody {k : Nat} (product : ProductCube base Y k) : BodyCube base Y k :=
  ⟨(clockChart (V := V) base k).forward.thenMap (atArgument (clockBase base k) product.val product.property),
    congrArg (clockChart (V := V) base k).forward.thenMap (atArgument_projects (clockBase base k) product.val product.property)⟩

theorem toBody_toProduct {k : Nat} (body : BodyCube base Y k) : toBody base (toProduct base body) = body := by
  apply Subtype.ext
  change (clockChart (V := V) base k).forward.thenMap
    (atArgument (clockBase base k) (abstract (clockBase base k) (openedBody base body) (openedBody_projects base body)) _) = _
  rw [atArgument_abstract]
  rfl

theorem toProduct_toBody {k : Nat} (product : ProductCube base Y k) :
    toProduct base (toBody base product) = product :=
  Subtype.ext (abstract_evaluation (clockBase base k) product.val product.property)

/-- Every substitution on the clock block commutes with pointwise
    evaluation at the original dependent argument. -/
theorem toBody_restrict {d e : Nat} (product : ProductCube base Y d) (sub : CubeSub d e) :
    toBody base (Fixed.restrict product sub) = Fixed.restrict (toBody base product) sub := by
  apply Subtype.ext
  exact congrArg (clockChart (V := V) base e).forward.thenMap
    (atArgument_pre (clockBase base d) (time S sub) product.val product.property).symm

theorem toProduct_restrict {d e : Nat} (body : BodyCube base Y d) (sub : CubeSub d e) :
    toProduct base (Fixed.restrict body sub) = Fixed.restrict (toProduct base body) sub := by
  calc
    toProduct base (Fixed.restrict body sub) =
        toProduct base (Fixed.restrict (toBody base (toProduct base body)) sub) := by rw [toBody_toProduct]
    _ = toProduct base (toBody base (Fixed.restrict (toProduct base body) sub)) := by rw [toBody_restrict]
    _ = Fixed.restrict (toProduct base body) sub := toProduct_toBody base _

/-- A strict isomorphism of the entire fixed-argument body cubical mapping
    presheaf and the fixed-base compact product cubical mapping presheaf. -/
def cubeIso : Iso (bodyCubes base Y) (productCubes base Y) where
  forward := ⟨toProduct base, fun value sub => (toProduct_restrict base value sub).symm⟩
  backward := ⟨toBody base, fun value sub => (toBody_restrict base value sub).symm⟩
  backward_forward := toBody_toProduct base
  forward_backward := toProduct_toBody base

/-- View the existing vertical path representation as a named
    one-dimensional body cube. -/
def nameBody (body : VerticalBody base Y) : BodyCube base Y 1 :=
  ⟨evaluate body.val, (evaluate_post body.val Y.family.projection).symm.trans
    ((congrArg evaluate body.property).trans (evaluate_constant (argument (V := V) base)))⟩

/-- View the existing vertical compact path as its named one-dimensional cube. -/
def nameProduct (product : VerticalProduct base Y) : ProductCube base Y 1 :=
  ⟨evaluate product.val, timed_over base product.val product.property⟩

theorem toProduct_rankOne (body : VerticalBody base Y) :
    toProduct base (nameBody base body) =
      nameProduct base (SignatureNativeCompactPiPathEquivalence.toProduct base body) :=
  Subtype.ext (evaluate_assemble base body.val body.property).symm

theorem toBody_rankOne (product : VerticalProduct base Y) :
    toBody base (nameProduct base product) =
      nameBody base (SignatureNativeCompactPiPathEquivalence.toBody base product) :=
  Subtype.ext (evaluate_readPath _).symm


section Boundaries

variable {K : Type v} {k : Nat} {degree : K → Nat} (probe : ∀ i, CubeSub k (degree i))
  (boundary : ∀ i, BodyCube base Y (degree i))

/-- Cubes with exactly the prescribed read at every probe. The probes may
    have different target ranks and need no extra compatibility premise. -/
abbrev BodyBoundary := {body : BodyCube base Y k // ∀ i, Fixed.restrict body (probe i) = boundary i}

abbrev ProductBoundary :=
  {product : ProductCube base Y k // ∀ i, Fixed.restrict product (probe i) = toProduct base (boundary i)}

def toProductBoundary (body : BodyBoundary base probe boundary) : ProductBoundary base probe boundary :=
  ⟨toProduct base body.val, fun i => (toProduct_restrict base body.val (probe i)).symm.trans
    (congrArg (toProduct base) (body.property i))⟩

def toBodyBoundary (product : ProductBoundary base probe boundary) : BodyBoundary base probe boundary :=
  ⟨toBody base product.val, fun i => (toBody_restrict base product.val (probe i)).symm.trans
    ((congrArg (toBody base) (product.property i)).trans (toBody_toProduct base (boundary i)))⟩

theorem toBodyBoundary_toProductBoundary (body : BodyBoundary base probe boundary) :
    toBodyBoundary base probe boundary (toProductBoundary base probe boundary body) = body :=
  Subtype.ext (toBody_toProduct base body.val)

theorem toProductBoundary_toBodyBoundary (product : ProductBoundary base probe boundary) :
    toProductBoundary base probe boundary (toBodyBoundary base probe boundary product) = product :=
  Subtype.ext (toProduct_toBody base product.val)

end Boundaries

end
end NatCubical.Glue.Sections.SignatureNativeCompactPiCubeEquivalence
