import CubicalSignatureCubicalElements

namespace NatCubical.Glue.Sections.SignatureCubicalSimplexCoordinates

open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)
open RoofNerves
open SignatureCubicalElements (Substitution Arrow)
open SignatureSimplicialRealization (Simplicial)

universe u

def cubes : SortCategory.{0,0} where
  Obj := Nat
  Hom := Substitution
  id := Substitution.id
  thenDo := Substitution.thenDo
  id_then := Substitution.id_then
  then_id := Substitution.then_id
  assoc := Substitution.assoc

def forget (P : Presheaf.{u}) : Functor (SignatureCubicalElements.category P) cubes where
  obj e := e.1
  map f := f.sub
  map_id _ := rfl
  map_comp _ _ := rfl

private def before {n : Nat} (i : (Nerve.ordinal n).Obj) : (Nerve.ordinal n).Hom 0 i :=
  ⟨Nat.zero_le _⟩

abbrev Coordinates (P : Presheaf.{u}) (n : Nat) :=
  Σ chain : Nerve.Simplex cubes n, P.At (chain.obj 0)

def read {P : Presheaf.{u}} {n : Nat} (simplex : Nerve.Simplex (SignatureCubicalElements.category P) n) :
    Coordinates P n :=
  ⟨simplex.comp (forget P), (simplex.obj 0).2⟩

/-- Given a chain of actual cube substitutions, the entire simplex
    of elements is determined by its value at the first cube. -/
def write {P : Presheaf.{u}} {n : Nat} (data : Coordinates P n) :
    Nerve.Simplex (SignatureCubicalElements.category P) n where
  obj i := ⟨data.1.obj i, SignatureCubicalElements.restrict P data.2 (data.1.map (before i))⟩
  map {a _b} arrow := ⟨data.1.map arrow,
    (SignatureCubicalElements.restrict_comp P data.2 (data.1.map (before a)) (data.1.map arrow)).trans
      (congrArg (SignatureCubicalElements.restrict P data.2)
        ((data.1.map_comp (before a) arrow).symm.trans (congrArg data.1.map (Subsingleton.elim _ _))))⟩
  map_id i := Arrow.ext (data.1.map_id i)
  map_comp f g := Arrow.ext (data.1.map_comp f g)

theorem write_read {P : Presheaf.{u}} {n : Nat} (x : Nerve.Simplex (SignatureCubicalElements.category P) n) :
    write (read x) = x := by
  have objects (i : (Nerve.ordinal n).Obj) : (write (read x)).obj i = x.obj i :=
    Sigma.ext rfl (heq_of_eq (x.map (before i)).reads)
  apply Functor.ext_pointwise objects
  intro a b f
  exact Arrow.heq_of_sub (objects a) (objects b) HEq.rfl

theorem read_write {P : Presheaf.{u}} {n : Nat} (data : Coordinates P n) : read (write data) = data := by
  refine Sigma.ext (Functor.ext_pointwise (fun _ => rfl) (fun _ => HEq.rfl)) ?_
  have atZero : data.1.map (before 0) = Substitution.id (data.1.obj 0) :=
    (congrArg data.1.map (Subsingleton.elim _ ((Nerve.ordinal n).id 0))).trans (data.1.map_id 0)
  change HEq (SignatureCubicalElements.restrict P data.2 (data.1.map (before 0))) data.2
  exact heq_of_eq ((congrArg (SignatureCubicalElements.restrict P data.2) atZero).trans
    (SignatureCubicalElements.restrict_id P data.2))

def revalue {P Q : Presheaf.{u}} {n : Nat} (f : Map P Q) (data : Coordinates P n) : Coordinates Q n :=
  ⟨data.1, f.apply data.2⟩

theorem read_map {P Q : Presheaf.{u}} {n : Nat} (f : Map P Q)
    (simplex : Nerve.Simplex (SignatureCubicalElements.category P) n) :
    read ((Simplicial.nerveMap (SignatureCubicalElements.map f)).apply simplex) = revalue f (read simplex) :=
  rfl

theorem write_map {P Q : Presheaf.{u}} {n : Nat} (f : Map P Q) (data : Coordinates P n) :
    (Simplicial.nerveMap (SignatureCubicalElements.map f)).apply (write data) = write (revalue f data) := by
  rw [← write_read ((Simplicial.nerveMap (SignatureCubicalElements.map f)).apply (write data)), read_map, read_write]

theorem nerveMap_injective {P Q : Presheaf.{u}} {f : Map P Q}
    (mono : ∀ d, Function.Injective (f.apply (d := d))) (n : Nat) :
    Function.Injective ((Simplicial.nerveMap (SignatureCubicalElements.map f)).apply (n := n)) := by
  intro a b same
  have coordinates : revalue f (read a) = revalue f (read b) := congrArg read same
  rcases value : read a with ⟨shape, original⟩
  rcases nextValue : read b with ⟨other, final⟩
  rw [value, nextValue] at coordinates
  have sameShape : shape = other := congrArg Sigma.fst coordinates
  cases sameShape
  have sameCube : original = final := mono _ (eq_of_heq ((Sigma.mk.inj coordinates).2))
  exact (write_read a).symm.trans ((congrArg write (value.trans ((congrArg (Sigma.mk shape) sameCube).trans
    nextValue.symm))).trans (write_read b))

end NatCubical.Glue.Sections.SignatureCubicalSimplexCoordinates
