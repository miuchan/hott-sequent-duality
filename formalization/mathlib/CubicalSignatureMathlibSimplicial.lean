import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct
import CubicalSignatureSimplicialHornProductReduction

namespace NatCubical.Glue.Sections.SignatureMathlibSimplicial

open CategoryTheory Opposite MonoidalCategory HomotopicalAlgebra
open scoped Simplicial SSet.modelCategoryQuillen
open SignatureSimplicialRealization (Simplicial)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves.Nerve
  (OrdinalMap constantTime)

universe u

def readOrdinal {a b : SimplexCategory} (f : a ⟶ b) : OrdinalMap a.len b.len :=
  ⟨fun i => f.toOrderHom i, fun le => f.toOrderHom.monotone le⟩

def nameOrdinal {a b : Nat} (f : OrdinalMap a b) : ⦋a⦌ ⟶ ⦋b⦌ :=
  SimplexCategory.mkHom ⟨f.value, fun _ _ le => f.mono le⟩

def toSSet (X : Simplicial.{u}) : SSet.{u} where
  obj a := X.grade a.unop.len
  map f := ↾X.restrict (readOrdinal f.unop)
  map_id a := by
    ext x
    change X.restrict (readOrdinal (𝟙 a).unop) x = x
    exact X.ident x
  map_comp f g := by
    ext x
    change X.restrict (readOrdinal (f ≫ g).unop) x =
      X.restrict (readOrdinal g.unop) (X.restrict (readOrdinal f.unop) x)
    exact (X.comp (readOrdinal g.unop) (readOrdinal f.unop) x).symm

def ofSSet (X : SSet.{u}) : Simplicial.{u} where
  grade n := X.obj (op ⦋n⦌)
  restrict a := X.map (nameOrdinal a).op
  ident {n} x := congrArg (fun f => f x) (X.map_id (op ⦋n⦌))
  comp a b x := (congrArg (fun f => f x) (X.map_comp (nameOrdinal b).op (nameOrdinal a).op)).symm

def toSSetMap {X Y : Simplicial.{u}} (f : Simplicial.Map X Y) : toSSet X ⟶ toSSet Y where
  app n := ↾f.apply
  naturality _ _ a := by
    ext x
    exact f.natural (readOrdinal a.unop) x

def ofSSetMap {X Y : SSet.{u}} (f : X ⟶ Y) : Simplicial.Map (ofSSet X) (ofSSet Y) where
  apply {n} := f.app (op ⦋n⦌)
  natural a x := congrArg (fun g => g x) (f.naturality (nameOrdinal a).op)

theorem of_to (X : Simplicial.{u}) : ofSSet (toSSet X) = X := rfl

theorem reindexObject (a : SimplexCategoryᵒᵖ) : op ⦋a.unop.len⦌ = a := by
  cases a
  rfl

def to_of (X : SSet.{u}) : toSSet (ofSSet X) ≅ X :=
  NatIso.ofComponents (fun a => eqToIso (congrArg X.obj (reindexObject a))) (by
    intro a b f
    rcases a with ⟨⟨n⟩⟩
    rcases b with ⟨⟨m⟩⟩
    ext x
    change X.map (nameOrdinal (readOrdinal f.unop)).op x = X.map f x
    have reads : nameOrdinal (readOrdinal f.unop) = f.unop := by
      ext i
      rfl
    rw [reads]
    rfl)

theorem of_to_map {X Y : Simplicial.{u}} (f : Simplicial.Map X Y) : HEq (ofSSetMap (toSSetMap f)) f :=
  HEq.rfl

theorem to_of_map {X Y : SSet.{u}} (f : X ⟶ Y) :
    toSSetMap (ofSSetMap f) ≫ (to_of Y).hom = (to_of X).hom ≫ f := by
  ext a x
  cases a
  rfl

private def readTime {a : SimplexCategoryᵒᵖ} (point : (Δ[1] : SSet.{u}).obj a) :
    OrdinalMap a.unop.len 1 :=
  readOrdinal (SSet.stdSimplex.objEquiv point)

def homotopyMap {X Y : Simplicial.{u}} {f g : Simplicial.Map X Y} (h : Simplicial.Homotopy f g) :
    toSSet X ⊗ (Δ[1] : SSet.{u}) ⟶ toSSet Y where
  app _ := ↾fun pair => h.value pair.1 (readTime pair.2)
  naturality {_ _} arrow := by
    ext pair
    exact h.natural (readOrdinal arrow.unop) pair.1 (readTime pair.2)

def toHomotopy {X Y : Simplicial.{u}} {f g : Simplicial.Map X Y} (h : Simplicial.Homotopy f g) :
    SSet.Homotopy (toSSetMap f) (toSSetMap g) := by
  refine ⟨homotopyMap h, ?_, ?_, ?_⟩
  · ext a x
    rcases a with ⟨⟨n⟩⟩
    exact h.zero x
  · ext a x
    rcases a with ⟨⟨n⟩⟩
    exact h.one x
  · ext a x
    exact False.elim x.1.property

def standardEquiv (n : Nat) (a : SimplexCategoryᵒᵖ) :
    (toSSet (SignatureBisimplicialSkeletalAttachment.representable n)).obj a ≃ (Δ[n] : SSet.{u}).obj a where
  toFun x := SSet.stdSimplex.objEquiv.symm (nameOrdinal x.down)
  invFun x := ⟨readOrdinal (SSet.stdSimplex.objEquiv x)⟩
  left_inv x := by
    simp only [Equiv.apply_symm_apply]
    rfl
  right_inv x := by
    apply SSet.stdSimplex.objEquiv.injective
    rw [Equiv.apply_symm_apply]
    ext i
    rfl

def standardIso (n : Nat) : toSSet (SignatureBisimplicialSkeletalAttachment.representable.{u} n) ≅ Δ[n] :=
  NatIso.ofComponents (fun a => (standardEquiv n a).toIso) (by
    intro a b g
    ext x
    change SSet.stdSimplex.objEquiv.symm (nameOrdinal ((readOrdinal g.unop).comp x.down)) =
      (Δ[n] : SSet.{u}).map g (SSet.stdSimplex.objEquiv.symm (nameOrdinal x.down))
    rw [SSet.stdSimplex.map_objEquiv_symm]
    apply congrArg SSet.stdSimplex.objEquiv.symm
    ext i
    rfl)

def hornEquiv (horn : SignatureSimplicialHorn.Shape) (a : SimplexCategoryᵒᵖ) :
    (toSSet (SignatureSimplicialHorn.domain.{u} horn)).obj a ≃ (Λ[horn.dim, horn.missing] : SSet.{u}).obj a where
  toFun x := ⟨standardEquiv horn.dim a x.val, by
    rcases a with ⟨⟨d⟩⟩
    obtain ⟨face, available, avoids⟩ := x.property
    exact (SSet.mem_horn_iff_notMem_range _ horn.missing).mpr
      ⟨face, available, fun ⟨i, equal⟩ => avoids i equal⟩⟩
  invFun x := ⟨(standardEquiv horn.dim a).symm x.val, by
    rcases a with ⟨⟨d⟩⟩
    obtain ⟨face, available, avoids⟩ := (SSet.mem_horn_iff_notMem_range x.val horn.missing).mp x.property
    exact ⟨face, available, fun i same => avoids ⟨i, same⟩⟩⟩
  left_inv x := Subtype.ext ((standardEquiv horn.dim a).left_inv x.val)
  right_inv x := Subtype.ext ((standardEquiv horn.dim a).right_inv x.val)

def hornIso (horn : SignatureSimplicialHorn.Shape) :
    toSSet (SignatureSimplicialHorn.domain.{u} horn) ≅ Λ[horn.dim, horn.missing] :=
  NatIso.ofComponents (fun a => (hornEquiv horn a).toIso) (by
    intro a b g
    ext x
    apply Subtype.ext
    exact congrArg (fun f => f x.val) ((standardIso horn.dim).hom.naturality g))

theorem hornIso_commutes (horn : SignatureSimplicialHorn.Shape) :
    toSSetMap (SignatureSimplicialHorn.inclusion.{u} horn) ≫ (standardIso horn.dim).hom =
      (hornIso horn).hom ≫ (SSet.horn horn.dim horn.missing).ι := by
  ext a x
  rfl

section Lifting

open SignatureSimplicialFiltrationLifting (Lifts)

theorem to_comp {A B C : Simplicial.{u}} (f : Simplicial.Map A B) (g : Simplicial.Map B C) :
    toSSetMap (f.thenMap g) = toSSetMap f ≫ toSSetMap g := rfl

theorem of_comp {A B C : SSet.{u}} (f : A ⟶ B) (g : B ⟶ C) :
    ofSSetMap (f ≫ g) = (ofSSetMap f).thenMap (ofSSetMap g) := rfl

theorem from_restricted {A B : Simplicial.{u}} (g : toSSet A ⟶ toSSet B) :
    toSSetMap (ofSSetMap g) = g := by
  ext a x
  cases a
  rfl

noncomputable def readLifting {A B C D : Simplicial.{u}}
    (left : Simplicial.Map A B) (right : Simplicial.Map C D)
    (lifts : HasLiftingProperty (toSSetMap left) (toSSetMap right)) : Lifts left right := fun square => by
  let check : CommSq (toSSetMap square.top) (toSSetMap left) (toSSetMap right) (toSSetMap square.bottom) :=
    ⟨congrArg (fun f => toSSetMap f) square.commutes⟩
  letI : check.HasLift := lifts.sq_hasLift check
  exact ⟨ofSSetMap check.lift, congrArg (fun f => ofSSetMap f) check.fac_left,
    congrArg (fun f => ofSSetMap f) check.fac_right⟩

theorem nameLifting {A B C D : Simplicial.{u}} {left : Simplicial.Map A B} {right : Simplicial.Map C D}
    (lifts : Lifts left right) : HasLiftingProperty (toSSetMap left) (toSSetMap right) where
  sq_hasLift {top bottom} square := by
    let lift := lifts ⟨ofSSetMap top, ofSSetMap bottom, congrArg (fun f => ofSSetMap f) square.w⟩
    exact CommSq.HasLift.mk' ⟨toSSetMap lift.map,
      (congrArg (fun f => toSSetMap f) lift.readsTop).trans (from_restricted top),
      (congrArg (fun f => toSSetMap f) lift.readsBottom).trans (from_restricted bottom)⟩

def hornArrowIso (horn : SignatureSimplicialHorn.Shape) :
    Arrow.mk (toSSetMap (SignatureSimplicialHorn.inclusion.{u} horn)) ≅
      Arrow.mk (SSet.horn.{u} horn.dim horn.missing).ι :=
  Arrow.isoMk (hornIso horn) (standardIso horn.dim) (hornIso_commutes horn).symm

theorem nameKan {A B : Simplicial.{u}} (f : Simplicial.Map A B) (lifts : SignatureSimplicialHorn.Kan f) :
    Fibration (toSSetMap f) := by
  rw [SSet.modelCategoryQuillen.fibration_iff]
  intro _ _ _ membership
  simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at membership
  obtain ⟨n, ⟨i⟩⟩ := membership
  exact (HasLiftingProperty.iff_of_arrow_iso_left (hornArrowIso ⟨n, i⟩) _).mp
    (nameLifting (lifts ⟨n, i⟩))

noncomputable def readKan {A B : Simplicial.{u}} (f : Simplicial.Map A B) [Fibration (toSSetMap f)] :
    SignatureSimplicialHorn.Kan f := fun horn =>
  readLifting _ f ((HasLiftingProperty.iff_of_arrow_iso_left (hornArrowIso horn) _).mpr
    (by cases horn with | mk n i => infer_instance))

end Lifting

section Box

open SignatureSimplicialBoundaryProduct (total box)
open SignatureSimplicialHorn (Shape subobject simplex)

variable (n : Nat) (horn : Shape)

private def totalEquiv (a : SimplexCategoryᵒᵖ) :
    (toSSet (total (X := simplex horn) n)).obj a ≃
      ((Δ[n] : SSet.{u}) ⊗ (Δ[horn.dim] : SSet.{u})).obj a :=
  Equiv.prodCongr (standardEquiv n a) (standardEquiv horn.dim a)

private def totalIso : toSSet (total (X := simplex.{u} horn) n) ≅
    (Δ[n] : SSet.{u}) ⊗ (Δ[horn.dim] : SSet.{u}) :=
  NatIso.ofComponents (fun a => (totalEquiv n horn a).toIso) (by
    intro a b g
    ext : 2
    funext x
    exact Prod.ext
      (congrArg (fun f => f x.1) ((standardIso n).hom.naturality g))
      (congrArg (fun f => f x.2) ((standardIso horn.dim).hom.naturality g)))

private abbrev mathlibBox := (SSet.boundary.{u} n).unionProd (SSet.horn horn.dim horn.missing)

private theorem boxMembership {a : SimplexCategoryᵒᵖ} (x : (toSSet (total (X := simplex.{u} horn) n)).obj a) :
    (box n (subobject horn)).holds x ↔ (totalEquiv n horn a x) ∈ (mathlibBox n horn).obj a := by
  classical
  rcases a with ⟨⟨k⟩⟩
  have left : (¬ Function.Surjective x.1.down.value) ↔
      standardEquiv n (op ⦋k⦌) x.1 ∈ (SSet.boundary.{u} n).obj (op ⦋k⦌) := by
    refine Iff.trans ?_ (SSet.mem_boundary_iff_notMem_range (standardEquiv n (op ⦋k⦌) x.1)).symm
    change (¬ Function.Surjective x.1.down.value) ↔ ∃ j, ¬ ∃ i, x.1.down.value i = j
    simp only [Function.Surjective, not_forall]
  have right : SignatureSimplicialHorn.inHorn horn x.2.down ↔
      standardEquiv horn.dim (op ⦋k⦌) x.2 ∈ (SSet.horn.{u} horn.dim horn.missing).obj (op ⦋k⦌) := by
    refine Iff.trans ?_ (SSet.mem_horn_iff_notMem_range (standardEquiv horn.dim (op ⦋k⦌) x.2) horn.missing).symm
    constructor
    · rintro ⟨j, available, avoids⟩
      exact ⟨j, available, fun ⟨i, same⟩ => avoids i same⟩
    · rintro ⟨j, available, avoids⟩
      exact ⟨j, available, fun i same => avoids ⟨i, same⟩⟩
  exact (or_congr left right).trans (or_comm.trans
    (SSet.Subcomplex.mem_unionProd_iff (SSet.boundary.{u} n) (SSet.horn horn.dim horn.missing)
      (totalEquiv n horn (op ⦋k⦌) x)).symm)

private def boxEquiv (a : SimplexCategoryᵒᵖ) :
    (toSSet (box n (subobject.{u} horn)).domain).obj a ≃ (mathlibBox n horn).toSSet.obj a :=
  Equiv.subtypeEquiv (totalEquiv n horn a) (boxMembership n horn)

private def boxIso : toSSet (box n (subobject.{u} horn)).domain ≅ (mathlibBox n horn).toSSet :=
  NatIso.ofComponents (fun a => (boxEquiv n horn a).toIso) (by
    intro a b g
    ext : 2
    funext x
    apply Subtype.ext
    exact congrArg (fun f => f x.val) ((totalIso n horn).hom.naturality g))

private def boxArrowIso :
    Arrow.mk (toSSetMap (box n (subobject.{u} horn)).include_) ≅ Arrow.mk (mathlibBox n horn).ι :=
  Arrow.isoMk (boxIso n horn) (totalIso n horn) (by ext a x; rfl)

/-- The ordinary boundary by horn rule through Mathlib's checked
    simplicial anodyne pushout-product theorem, without the model-category
    axioms about weak equivalences. -/
noncomputable def basicProducts : SignatureSimplicialHornProductReduction.BasicProducts.{u} := fun n horn {_ _} test kan => by
  have fibrant := nameKan test kan
  letI : NeZero horn.dim := ⟨Nat.ne_of_gt horn.positive⟩
  have anodyne : SSet.anodyneExtensions (mathlibBox n horn).ι :=
    SSet.anodyneExtensions_unionProd_ι _ _ (SSet.anodyneExtensions.horn_ι horn.missing)
  have lifting := anodyne (toSSetMap test) ((HomotopicalAlgebra.fibration_iff _).mp fibrant)
  exact readLifting _ test ((HasLiftingProperty.iff_of_arrow_iso_left (boxArrowIso n horn) _).mpr lifting)

end Box

end NatCubical.Glue.Sections.SignatureMathlibSimplicial
