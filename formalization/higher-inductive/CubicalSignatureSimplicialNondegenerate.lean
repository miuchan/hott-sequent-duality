import CubicalSignatureSimplicialRealization
import CubicalSignatureSimplicialOrdinalFactorization

namespace NatCubical.Glue.Sections.SignatureSimplicialNondegenerate

open SignatureSimplicialRealization (Simplicial)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves.Nerve
open SignatureSimplicialOrdinals

universe u

variable {X : Simplicial.{u}}

def Nondegenerate (X : Simplicial.{u}) {n : Nat} (x : X.grade n) : Prop :=
  ¬ ∃ (m : Nat), m < n ∧ ∃ (shape : OrdinalMap n m), Function.Surjective shape.value ∧
    ∃ y : X.grade m, X.restrict shape y = x

theorem nondegenerate_injective {m n : Nat} {shape : OrdinalMap m n} {y : X.grade n}
    (nd : Nondegenerate X (X.restrict shape y)) : Function.Injective shape.value := by
  cases m with
  | zero =>
    intro a b _
    exact Fin.ext (by have := a.isLt; have := b.isLt; omega)
  | succ m =>
    by_cases injective : Function.Injective shape.value
    · exact injective
    · obtain ⟨k, same⟩ := repeated_adjacent shape injective
      have reads := (X.comp (collapse k) ((skip k).comp shape) y).trans
        (congrArg (fun a : OrdinalMap (m+1) n => X.restrict a y) (collapse_factor shape k same))
      exact False.elim (nd ⟨m, Nat.lt_succ_self m, collapse k, collapse_onto k, _, reads⟩)

/-- The degree, the nondegenerate simplex, and the degeneracy map are
    all part of the normal form of the original simplex. -/
structure Form (X : Simplicial.{u}) {n : Nat} (x : X.grade n) where
  degree : Nat
  simplex : X.grade degree
  nondegenerate : Nondegenerate X simplex
  projection : OrdinalMap n degree
  onto : Function.Surjective projection.value
  reads : X.restrict projection simplex = x

namespace Form

theorem exists_form {n : Nat} (x : X.grade n) : Nonempty (Form X x) := by
  induction n using Nat.strongRecOn with
  | ind n smaller =>
    by_cases nondegenerate : Nondegenerate X x
    · exact ⟨⟨n, x, nondegenerate, OrdinalMap.identity n, fun i => ⟨i, rfl⟩, X.ident x⟩⟩
    · have decomposed : ∃ (m : Nat), m < n ∧ ∃ (shape : OrdinalMap n m), Function.Surjective shape.value ∧
          ∃ y : X.grade m, X.restrict shape y = x :=
        Classical.byContradiction (fun missing => nondegenerate missing)
      obtain ⟨m, smallerDimension, shape, onto, y, read⟩ := decomposed
      obtain ⟨form⟩ := smaller m smallerDimension y
      exact ⟨⟨form.degree, form.simplex, form.nondegenerate, shape.comp form.projection, form.onto.comp onto,
        (X.comp shape form.projection form.simplex).symm.trans ((congrArg (X.restrict shape) form.reads).trans read)⟩⟩

noncomputable def normalize {n : Nat} (x : X.grade n) : Form X x := Classical.choice (exists_form x)

theorem degree_le {n : Nat} {x : X.grade n} (form : Form X x) : form.degree ≤ n :=
  length_le_of_surjective form.projection form.onto

theorem degree_transport {n : Nat} {x y : X.grade n} (same : x = y) (form : Form X x) :
    (same ▸ form : Form X y).degree = form.degree := by
  cases same
  rfl

private theorem reads_section {m n : Nat} (f : OrdinalMap n m) (s : OrdinalMap m n)
    (split : s.comp f = OrdinalMap.identity m) (z : X.grade m) : X.restrict s (X.restrict f z) = z :=
  (X.comp s f z).trans ((congrArg (fun a : OrdinalMap m m => X.restrict a z) split).trans (X.ident z))

/-- A degeneracy collapsed by the second presentation must also be
    collapsed by the first. A section through two proposed distinct
    preimages would otherwise make its nondegenerate simplex degenerate. -/
private theorem fibres {n : Nat} {x : X.grade n} (first second : Form X x) {i j : Fin (n+1)}
    (same : second.projection.value i = second.projection.value j) : first.projection.value i = first.projection.value j := by
  by_cases agrees : first.projection.value i = first.projection.value j
  · exact agrees
  · let s := chooseSectionAt first.projection first.onto i j
    have split := chooseSectionAt_comp first.projection first.onto i j
    have one := chooseSectionAt_first first.projection first.onto i j
    have two := chooseSectionAt_second first.projection first.onto agrees
    have reads : X.restrict (s.comp second.projection) second.simplex = first.simplex :=
      (X.comp s second.projection second.simplex).symm.trans
        ((congrArg (X.restrict s) (second.reads.trans first.reads.symm)).trans (reads_section first.projection s split first.simplex))
    have injective : Function.Injective (s.comp second.projection).value := by
      apply nondegenerate_injective
      exact reads.symm ▸ first.nondegenerate
    have equal : (s.comp second.projection).value (first.projection.value i) =
        (s.comp second.projection).value (first.projection.value j) :=
      (congrArg second.projection.value one).trans (same.trans (congrArg second.projection.value two).symm)
    exact injective equal

theorem unique {n : Nat} {x : X.grade n} (first second : Form X x) : first = second := by
  have common := sameFibres first.projection second.projection first.onto second.onto
    (fun _ _ => ⟨fibres second first, fibres first second⟩)
  cases first with
  | mk p y nd f covers reads =>
    cases second with
    | mk q z nd' g covers' reads' =>
      rcases common with ⟨levels, same⟩
      change p = q at levels
      subst q
      have mapSame : f = g := eq_of_heq same
      subst g
      have value : y = z := by
        let s := chooseSection f covers
        have split := chooseSection_comp f covers
        exact (reads_section f s split y).symm.trans
          ((congrArg (X.restrict s) (reads.trans reads'.symm)).trans (reads_section f s split z))
      subst z
      rfl

def precompose {m n : Nat} {x : X.grade n} (form : Form X x) (shape : OrdinalMap m n)
    (onto : Function.Surjective shape.value) : Form X (X.restrict shape x) where
  degree := form.degree
  simplex := form.simplex
  nondegenerate := form.nondegenerate
  projection := shape.comp form.projection
  onto := form.onto.comp onto
  reads := (X.comp shape form.projection form.simplex).symm.trans (congrArg (X.restrict shape) form.reads)

end Form

noncomputable def dimension (X : Simplicial.{u}) {n : Nat} (x : X.grade n) : Nat := (Form.normalize x).degree

/-- Any presentation through a smaller ordinal bounds the degree of the
    unique nondegenerate simplex. The map need not be onto. -/
theorem dimension_le_of_restrict {m n : Nat} (shape : OrdinalMap m n) (y : X.grade n) :
    dimension X (X.restrict shape y) ≤ n := by
  let part := factor shape
  let core := Form.normalize (X.restrict part.inclusion y)
  let total := core.precompose part.image part.image_onto
  have reads : X.restrict part.image (X.restrict part.inclusion y) = X.restrict shape y :=
    (X.comp part.image part.inclusion y).trans (congrArg (fun a : OrdinalMap m n => X.restrict a y) part.factors)
  have stays : (Form.normalize (X.restrict shape y)).degree = core.degree := by
    have recalled : (reads ▸ total : Form X (X.restrict shape y)).degree = core.degree := Form.degree_transport reads total
    exact (congrArg (fun f : Form X (X.restrict shape y) => f.degree) (Form.unique _ (reads ▸ total))).trans recalled
  change (Form.normalize (X.restrict shape y)).degree ≤ n
  exact stays.symm ▸ Nat.le_trans core.degree_le (length_le part.inclusion part.inclusion_injective)

theorem dimension_restrict_le {m n : Nat} (shape : OrdinalMap m n) (x : X.grade n) :
    dimension X (X.restrict shape x) ≤ dimension X x := by
  let form := Form.normalize x
  have reads : X.restrict (shape.comp form.projection) form.simplex = X.restrict shape x :=
    (X.comp shape form.projection form.simplex).symm.trans (congrArg (X.restrict shape) form.reads)
  exact reads ▸ dimension_le_of_restrict (shape.comp form.projection) form.simplex

theorem dimension_map_le {Y : Simplicial.{u}} (f : Simplicial.Map X Y) {n : Nat} (x : X.grade n) :
    dimension Y (f.apply x) ≤ dimension X x := by
  let form := Form.normalize x
  have reads : Y.restrict form.projection (f.apply form.simplex) = f.apply x :=
    (f.natural form.projection form.simplex).symm.trans (congrArg f.apply form.reads)
  exact reads ▸ dimension_le_of_restrict form.projection (f.apply form.simplex)

theorem dimension_iff {n limit : Nat} (x : X.grade n) : dimension X x ≤ limit ↔
    ∃ m, m ≤ limit ∧ ∃ (shape : OrdinalMap n m) (y : X.grade m), X.restrict shape y = x := by
  constructor
  · intro bounded
    let form := Form.normalize x
    exact ⟨form.degree, bounded, form.projection, form.simplex, form.reads⟩
  · rintro ⟨m, bounded, shape, y, reads⟩
    exact reads ▸ (Nat.le_trans (dimension_le_of_restrict shape y) bounded)

theorem nondegenerate_iff {n : Nat} (x : X.grade n) : Nondegenerate X x ↔ dimension X x = n := by
  constructor
  · intro distinct
    let canonical : Form X x := ⟨n, x, distinct, OrdinalMap.identity n, fun i => ⟨i, rfl⟩, X.ident x⟩
    exact congrArg Form.degree (Form.unique (Form.normalize x) canonical)
  · intro top ⟨m, smaller, shape, _, y, reads⟩
    have bounded : dimension X x ≤ m := reads ▸ dimension_le_of_restrict shape y
    exact Nat.not_lt_of_ge (top ▸ bounded) smaller

/-- The ordinary simplicial skeleton as a subpresheaf. -/
noncomputable def skeleton (X : Simplicial.{u}) (n : Nat) : Simplicial.{u} where
  grade q := {x : X.grade q // dimension X x ≤ n}
  restrict a x := ⟨X.restrict a x.1, Nat.le_trans (dimension_restrict_le a x.1) x.2⟩
  ident x := Subtype.ext (X.ident x.val)
  comp a b x := Subtype.ext (X.comp a b x.val)

noncomputable def skeletonMap {Y : Simplicial.{u}} (f : Simplicial.Map X Y) (n : Nat) :
    Simplicial.Map (skeleton X n) (skeleton Y n) where
  apply x := ⟨f.apply x.val, Nat.le_trans (dimension_map_le f x.val) x.property⟩
  natural a x := Subtype.ext (f.natural a x.val)

noncomputable def inclusion {m n : Nat} (le : m ≤ n) : Simplicial.Map (skeleton X m) (skeleton X n) where
  apply x := ⟨x.val, Nat.le_trans x.property le⟩
  natural _ _ := rfl

noncomputable def toSimplicial (X : Simplicial.{u}) (n : Nat) : Simplicial.Map (skeleton X n) X where
  apply := Subtype.val
  natural _ _ := rfl

/-- Compatible maps out of every skeleton, with the actual inclusion
    of simplices in each comparison. -/
structure Cocone (X Y : Simplicial.{u}) where
  stage : ∀ n, Simplicial.Map (skeleton X n) Y
  agrees : ∀ {m n} (le : m ≤ n), (inclusion le).thenMap (stage n) = stage m

namespace Cocone

variable {Y : Simplicial.{u}} (cocone : Cocone X Y)

private theorem atStage {n m k : Nat} (x : X.grade n) (le : dimension X x ≤ m) (next : m ≤ k) :
    (cocone.stage k).apply ⟨x, Nat.le_trans le next⟩ = (cocone.stage m).apply ⟨x, le⟩ :=
  congrArg (fun f : Simplicial.Map (skeleton X m) Y => f.apply ⟨x, le⟩) (cocone.agrees next)

/-- The original simplicial set is the colimit of its skeleta. A
    simplex already occurs at the degree of its nondegenerate part. -/
noncomputable def descend : Simplicial.Map X Y where
  apply x := (cocone.stage (dimension X x)).apply ⟨x, Nat.le_refl _⟩
  natural a x := (cocone.atStage (X.restrict a x) (Nat.le_refl _) (dimension_restrict_le a x)).symm.trans
    ((cocone.stage (dimension X x)).natural a ⟨x, Nat.le_refl _⟩)

theorem descend_stage (n : Nat) : (toSimplicial X n).thenMap cocone.descend = cocone.stage n :=
  Simplicial.Map.ext fun x => (cocone.atStage x.val (Nat.le_refl _) x.property).symm

theorem descend_unique (f : Simplicial.Map X Y)
    (reads : ∀ n, (toSimplicial X n).thenMap f = cocone.stage n) : f = cocone.descend :=
  Simplicial.Map.ext fun x => congrArg
    (fun g : Simplicial.Map (skeleton X (dimension X x)) Y => g.apply ⟨x, Nat.le_refl _⟩) (reads (dimension X x))

end Cocone

end NatCubical.Glue.Sections.SignatureSimplicialNondegenerate
