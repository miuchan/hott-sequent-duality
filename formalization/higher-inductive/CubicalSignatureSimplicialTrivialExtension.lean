import CubicalSignatureSimplicialDependentSections

namespace NatCubical.Glue.Sections.SignatureSimplicialTrivialExtension

open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Inverse)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves.Nerve (OrdinalMap)
open SignatureSimplicialRealization (Simplicial)
open SignatureSimplicialFiltrationLifting (Square Lifts)
open SignatureSimplicialDependentSections
open SignatureSimplicialMappingObject (sample)

universe u
noncomputable section

variable {A B C E T : Simplicial.{u}}

abbrev Monic (f : Simplicial.Map A B) := ∀ d, Function.Injective (f.apply (n := d))

/-- The ordinary trivial-fibration lifting property, with all simplicial monomorphisms as tests. -/
abbrev Trivial (p : Simplicial.Map A B) :=
  ∀ {U V : Simplicial.{u}} (test : Simplicial.Map U V), Monic test → Lifts test p

/-- Pull back the actual lift against a fixed map along an arbitrary base map. -/
def pullbackLifts (q : Simplicial.Map E B) (g : Simplicial.Map A B) (i : Simplicial.Map C T)
    (lifts : Lifts i q) : Lifts i (right q g) := fun square => by
  let newSquare : Square i q :=
    ⟨square.top.thenMap (left q g), square.bottom.thenMap g,
      Simplicial.Map.ext fun point => (square.top.apply point).property.trans
        (congrArg g.apply (congrArg (fun map : Simplicial.Map C A => map.apply point) square.commutes))⟩
  let chosen := lifts newSquare
  let assembled : Simplicial.Map T (pullback q g) :=
    ⟨fun point => ⟨(chosen.map.apply point, square.bottom.apply point),
      congrArg (fun map : Simplicial.Map T B => map.apply point) chosen.readsBottom⟩,
      fun a point => Subtype.ext (Prod.ext (chosen.map.natural a point) (square.bottom.natural a point))⟩
  exact ⟨assembled, Simplicial.Map.ext fun point => Subtype.ext (Prod.ext
    (congrArg (fun map : Simplicial.Map C E => map.apply point) chosen.readsTop)
    (congrArg (fun map : Simplicial.Map C A => map.apply point) square.commutes).symm), rfl⟩

def pullbackTrivial (q : Simplicial.Map E B) (g : Simplicial.Map A B) (trivial : Trivial q) : Trivial (right q g) :=
  fun i monic => pullbackLifts q g i (trivial i monic)

/-- Every ordinary trivial fibration has specified original Kan lifts. -/
def trivialKan (q : Simplicial.Map A B) (trivial : Trivial q) : SignatureSimplicialHorn.Kan q :=
  fun horn => trivial (SignatureSimplicialHorn.inclusion horn) (fun _ _ _ same => Subtype.ext same)

private theorem monicPullMap (q : Simplicial.Map E B) {g : Simplicial.Map A B} {h : Simplicial.Map C B}
    (i : Simplicial.Map A C) (over : i.thenMap h = g) (monic : Monic i) : Monic (pullMap q i over) :=
  fun n _ _ same => Subtype.ext (Prod.ext (congrArg (fun value => value.val.1) same)
    (monic n (congrArg (fun value => value.val.2) same)))

/-- Dependent sections preserve trivial fibrations along all maps. This
    uses the original monic pullback of the whole lifting square. -/
def sectionsTrivial (q : Simplicial.Map E B) (r : Simplicial.Map T E) (trivial : Trivial r) : Trivial (project q r) :=
  fun i monic square => by
    let h := square.bottom
    let g := i.thenMap h
    let j : Simplicial.Map (pullback q g) (pullback q h) := pullMap q i rfl
    let top := evaluate q r g square.top square.commutes
    let lifted := trivial j (monicPullMap q i rfl monic)
      ⟨top, left q h, evaluate_reads q r g square.top square.commutes⟩
    let next := transpose q r h lifted.map lifted.readsBottom
    have over : (i.thenMap next).thenMap (project q r) = g := rfl
    have readBack := evaluate_transpose q r h lifted.map lifted.readsBottom
    have compare : evaluate q r g (i.thenMap next) over = top :=
      (evaluate_precompose q r h i next rfl).trans ((congrArg j.thenMap readBack).trans lifted.readsTop)
    let Names := {map : Simplicial.Map (pullback q g) T // map.thenMap r = left q g}
    let firstName : Names := ⟨evaluate q r g (i.thenMap next) over, evaluate_reads q r g (i.thenMap next) over⟩
    let lastName : Names := ⟨top, evaluate_reads q r g square.top square.commutes⟩
    have sameName : firstName = lastName := Subtype.ext compare
    have readSections := congrArg (fun named : Names => transpose q r g named.val named.property) sameName
    have readsTop : i.thenMap next = square.top :=
      (transpose_evaluate q r g (i.thenMap next) over).symm.trans
        (readSections.trans (transpose_evaluate q r g square.top square.commutes))
    exact ⟨next, readsTop, rfl⟩

section OriginalBase

variable (i : Simplicial.Map A B) (p : Simplicial.Map T A)

private def nameAtMono (monic : Monic i) : Simplicial.Map T (sections i p) :=
  transpose i p (p.thenMap i) (right i (p.thenMap i))
    (Simplicial.Map.ext fun point => monic _ point.property.symm)

/-- The actual extension restricted to its original base. -/
abbrev OriginalBase := pullback i (project i p)

/-- Name an original fibre element by all its restrictions. Monicity of
    the base inclusion ensures each requested probe is in the original fibre. -/
def toOriginalBase (monic : Monic i) : Simplicial.Map T (OriginalBase i p) :=
  ⟨fun point => ⟨(p.apply point, (nameAtMono i p monic).apply point), rfl⟩,
    fun a point => Subtype.ext (Prod.ext (p.natural a point) ((nameAtMono i p monic).natural a point))⟩

/-- The counit reads the original simplex from its named local section. -/
def fromOriginalBase : Simplicial.Map (OriginalBase i p) T :=
  evaluate i p (project i p) (Simplicial.Map.identity _) rfl

@[simp] theorem toOriginalBase_over (monic : Monic i) :
    (toOriginalBase i p monic).thenMap (left i (project i p)) = p := rfl

@[simp] theorem fromOriginalBase_over : (fromOriginalBase i p).thenMap p = left i (project i p) :=
  evaluate_reads i p _ _ _

private theorem collapse_at {n : Nat} (point : (OriginalBase i p).grade n) :
    (fromOriginalBase i p).apply point = point.val.2.2.map.apply
      ⟨(point.val.1, ⟨OrdinalMap.identity n⟩), point.property.trans (B.ident _).symm⟩ := rfl

/-- Exact counit of dependent sections along a monomorphism. This recovers
    the original fibration over its actual base, in every degree. -/
def originalBaseInverse (monic : Monic i) : Inverse (E := Simplicial.category) (toOriginalBase i p monic) := by
  refine ⟨fromOriginalBase i p, ?_, ?_⟩
  · apply Simplicial.Map.ext
    intro n point
    change T.restrict (OrdinalMap.identity n) point = point
    exact T.ident point
  · apply Simplicial.Map.ext
    intro n point
    let original := (fromOriginalBase i p).apply point
    have over : p.apply original = point.val.1 :=
      congrArg (fun map : Simplicial.Map (OriginalBase i p) A => map.apply point) (fromOriginalBase_over i p)
    have base : i.apply (p.apply original) = point.val.2.1 := (congrArg i.apply over).trans point.property
    apply Subtype.ext (Prod.ext over ?_)
    apply gradeExt i p base
    intro d old shape _ oldOver
    change T.restrict shape original = point.val.2.2.map.apply ⟨(old, ⟨shape⟩), oldOver⟩
    let generic : (pullback i (sample point.val.2.1)).grade n :=
      ⟨(point.val.1, ⟨OrdinalMap.identity n⟩), point.property.trans (B.ident _).symm⟩
    have oldRead : A.restrict shape point.val.1 = old := monic d
      ((i.natural shape point.val.1).trans ((congrArg (B.restrict shape) point.property).trans oldOver.symm))
    exact (congrArg (T.restrict shape) (collapse_at i p point)).trans
      ((point.val.2.2.map.natural shape generic).symm.trans
        (congrArg point.val.2.2.map.apply (Subtype.ext (Prod.ext oldRead rfl))))

end OriginalBase

/-- A concrete extension and its strict pullback comparison over the
    original base. The orientation puts the original base first. -/
structure Extension (i : Simplicial.Map A B) (p : Simplicial.Map T A) where
  total : Simplicial.{u}
  projection : Simplicial.Map total B
  kan : SignatureSimplicialHorn.Kan projection
  into : Simplicial.Map T (pullback i projection)
  onto : Inverse (E := Simplicial.category) into
  reads : into.thenMap (left i projection) = p

/-- Trivial fibrations extend along arbitrary simplicial monomorphisms by
    the actual dependent product, with an exact isomorphism on restriction. -/
def extendTrivial (i : Simplicial.Map A B) (p : Simplicial.Map T A) (monic : Monic i) (trivial : Trivial p) :
    Extension i p :=
  ⟨sections i p, project i p, trivialKan _ (sectionsTrivial i p trivial),
    toOriginalBase i p monic, originalBaseInverse i p monic, rfl⟩

theorem extendTrivial_projection (i : Simplicial.Map A B) (p : Simplicial.Map T A) (monic : Monic i) (trivial : Trivial p) :
    Nonempty (Trivial (extendTrivial i p monic trivial).projection) := ⟨sectionsTrivial i p trivial⟩

end
end NatCubical.Glue.Sections.SignatureSimplicialTrivialExtension
