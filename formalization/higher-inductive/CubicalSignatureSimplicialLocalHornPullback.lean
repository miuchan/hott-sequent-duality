import CubicalSignatureSimplicialNonemptyFaces
import CubicalSignatureSimplicialFiniteUnion
import CubicalSignatureSimplicialFibreFromBaseVertex

namespace NatCubical.Glue.Sections.SignatureSimplicialLocalHornPullback

open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Inverse)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.GuardedCarrierReflection
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves.Nerve (OrdinalMap)
open SignatureSimplicialRealization (Simplicial)
open SignatureSimplicialBoundaryProduct (Subobject)
open SignatureSimplicialDependentSections (pullback pullMap)
open SignatureSimplicialMappingObject (simplexMap)
open SignatureSimplicialFiniteUnion
  (finiteIntersection finiteIntersection_iff finiteUnion finiteUnion_iff
    finiteUnionInverse restrictInverseOfIff restrictMap keepsFiniteUnion keepsFiniteIntersection)
open SignatureSimplicialNonemptyFaces (Chart choose name_include factor_reads)
open SignatureSimplicialFibrantReduction (nativeRealization)

universe u
noncomputable section

variable {X Y : Simplicial.{u}} (f : Simplicial.Map X Y) {n : Nat} (base : Simplicial.Map (SignatureBisimplicialSkeletalAttachment.representable n) Y)

private abbrev full := pullback f base

/-- Restrict the strict inverse image to the simplex spanned by its
    specified retained vertices. -/
def retained (keep : Fin (n+1) → Prop) : Subobject (full f base) where
  holds point := ∀ i, keep (point.val.2.down.value i)
  restrict shape _ inside := fun i => inside (shape.value i)

variable {keep : Fin (n+1) → Prop} (chart : Chart keep)

private abbrev smallBase := (simplexMap chart.inclusion).thenMap base

/-- The strict inverse image of a nonempty face is precisely the
    corresponding retained subobject of the full inverse image. -/
def faceMap : Simplicial.Map (pullback f (smallBase base chart)) (retained f base keep).domain where
  apply point := ⟨⟨(point.val.1, ⟨point.val.2.down.comp chart.inclusion⟩), point.property⟩,
    fun i => (chart.image (chart.inclusion.value (point.val.2.down.value i))).mp ⟨_, rfl⟩⟩
  natural _ _ := rfl

private def faceMapBack : Simplicial.Map (retained f base keep).domain (pullback f (smallBase base chart)) where
  apply point :=
    ⟨(point.val.val.1, ⟨SignatureSimplicialNonemptyFaces.factor chart point.val.val.2.down point.property⟩),
      point.val.property.trans ((congrArg (fun map => base.apply ⟨map⟩)
        (factor_reads chart point.val.val.2.down point.property)).symm)⟩
  natural shape point := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · exact (SignatureSimplicialNonemptyFaces.read.{u} chart).natural shape
        ⟨point.val.val.2, point.property⟩

def faceMapInverse : Inverse (E := Simplicial.category) (faceMap f base chart) where
  inv := faceMapBack f base chart
  forward_inv := Simplicial.Map.ext fun point => Subtype.ext (Prod.ext rfl
    (congrArg (fun map : Simplicial.Map (SignatureBisimplicialSkeletalAttachment.representable chart.dimension) (SignatureBisimplicialSkeletalAttachment.representable chart.dimension) => map.apply point.val.2)
      (SignatureSimplicialNonemptyFaces.inverse.{u} chart).forward_inv))
  inv_forward := Simplicial.Map.ext fun point => Subtype.ext (Subtype.ext (Prod.ext rfl
    (congrArg ULift.up (factor_reads chart point.val.val.2.down point.property))))

theorem faceMap_reads :
    (faceMap f base chart).thenMap (retained f base keep).include_ =
      pullMap f (simplexMap chart.inclusion) rfl := rfl

/-- The exact simplex-local hypothesis: restricting the strict inverse
    image to any original sub-simplex is inverted upon realization. -/
abbrev LocalChanges :=
  ∀ {m : Nat} (shape : OrdinalMap m n),
    Inverse (nativeRealization.functor.map (pullMap f (simplexMap shape) (g := (simplexMap shape).thenMap base) rfl))

private def vertexOrdinal (i : Fin (n+1)) : OrdinalMap 0 n :=
  ⟨fun _ => i, fun _ => Fin.le_refl _⟩

private abbrev vertexBase (i : Fin (n+1)) := (simplexMap (vertexOrdinal i)).thenMap base

private abbrev vertexFibre (i : Fin (n+1)) := pullback f (vertexBase base i)

private def vertexInFull (i : Fin (n+1)) : Simplicial.Map (vertexFibre f base i) (full f base) :=
  pullMap f (simplexMap (vertexOrdinal i)) rfl

private def vertexInFace (i : Fin (n+1)) (within : keep i) :
    Simplicial.Map (vertexFibre f base i) (retained f base keep).domain :=
  ⟨fun point => ⟨(vertexInFull f base i).apply point, fun _ => within⟩, fun _ _ => rfl⟩

/-- Use the original vertex inclusions into the entire simplex to
    compare the vertex to every retained face containing it. -/
def vertexInFaceInverse (localChanges : LocalChanges f base) (i : Fin (n+1)) (within : keep i) :
    Inverse (nativeRealization.functor.map (vertexInFace f base (keep := keep) i within)) := by
  let into := faceMapInverse f base chart
  let j := Classical.choose ((chart.image i).mpr within)
  have names := Classical.choose_spec ((chart.image i).mpr within)
  let pos := vertexOrdinal j
  have composed : pos.comp chart.inclusion = vertexOrdinal i := SignatureSimplicialOrdinals.ext fun _ => names
  have gEq : (simplexMap pos).thenMap (smallBase base chart) = vertexBase base i :=
    congrArg (fun shape : OrdinalMap 0 n => (simplexMap shape).thenMap base) composed
  let step := pullMap f (simplexMap pos) gEq
  have square : step.thenMap (pullMap f (simplexMap chart.inclusion) rfl) = vertexInFull f base i :=
    Simplicial.Map.ext fun point => Subtype.ext (Prod.ext rfl
      (congrArg (fun shape : OrdinalMap 0 n => ULift.up (point.val.2.down.comp shape)) composed))
  let r := nativeRealization.functor
  have stepInv : Inverse (r.map step) := by
    let K := SignatureSimplicialKanHomotopyCategory.category
    have q :=
      (r.map_comp step (pullMap f (simplexMap chart.inclusion) rfl)).symm.trans
        ((congrArg r.map square).trans (K.then_id (r.map (vertexInFull f base i))).symm)
    exact InvertibleSquare.top q (localChanges (vertexOrdinal i)) (localChanges chart.inclusion)
      ⟨_, K.id_then _, K.id_then _⟩
  have reads : step.thenMap (faceMap f base chart) = vertexInFace f base i within := by
    apply Simplicial.Map.ext
    intro _ point
    exact Subtype.ext (Subtype.ext (Prod.ext rfl
      (congrArg (fun shape : OrdinalMap 0 n => ULift.up (point.val.2.down.comp shape)) composed)))
  exact reads ▸ nativeRealization.composed stepInv
    (nativeRealization.strictInverse (faceMap f base chart) into.inv into.forward_inv into.inv_forward)

section Horn

open SignatureSimplicialHorn (Shape)
variable (horn : Shape) (base : Simplicial.Map (SignatureBisimplicialSkeletalAttachment.representable horn.dim) Y)

private abbrev FaceIndex := {j : Fin (horn.dim+1) // j ≠ horn.missing}

private def everyFace : List (FaceIndex horn) :=
  (List.finRange (horn.dim+1)).filterMap fun j =>
    if h : j ≠ horn.missing then some ⟨j, h⟩ else none

private theorem everyFace_mem (j : FaceIndex horn) : j ∈ everyFace horn := by
  apply List.mem_filterMap.mpr
  have found : j.val ∈ List.finRange (horn.dim+1) := List.mem_finRange j.val
  exact ⟨j.val, found, by simp [j.property]⟩

private theorem everyFace_nonempty : everyFace horn ≠ [] := by
  let available : FaceIndex horn :=
    if h : (0 : Fin (horn.dim+1)) = horn.missing then
      ⟨⟨1, by have := horn.positive; omega⟩, by intro same; have read : (1 : Nat) = 0 := congrArg Fin.val (same.trans h.symm); omega⟩
    else ⟨0, h⟩
  intro empty
  have found := everyFace_mem horn available
  rw [empty] at found
  exact List.not_mem_nil found

private def vertexFull (_ : FaceIndex horn) : Subobject (vertexFibre f base horn.missing) :=
  ⟨fun _ => True, fun _ _ _ => trivial⟩

private def faceImage (j : FaceIndex horn) : Subobject (full f base) :=
  retained f base (· ≠ j.val)

private theorem vertex_stays (j : FaceIndex horn) :
    SignatureSimplicialFiniteUnion.Preserves (vertexInFull f base horn.missing) (vertexFull f horn base j) (faceImage f horn base j) :=
  fun _ _ _ => Ne.symm j.property

private def hornImage : Subobject (full f base) where
  holds x := SignatureSimplicialHorn.inHorn horn x.val.2.down
  restrict shape x fits :=
    (SignatureSimplicialHorn.subobject horn).restrict shape x.val.2 fits

private theorem hornImage_iff (x : (full f base).grade k) :
    (finiteUnion (faceImage f horn base) (everyFace horn)).holds x ↔ (hornImage f horn base).holds x := by
  rw [finiteUnion_iff]
  constructor
  · rintro ⟨face, _, read⟩
    exact ⟨face.val, face.property, read⟩
  · rintro ⟨face, available, read⟩
    exact ⟨⟨face, available⟩, everyFace_mem horn ⟨face, available⟩, read⟩

private def hornName : Simplicial.Map
    (pullback f ((SignatureSimplicialHorn.inclusion horn).thenMap base)) (hornImage f horn base).domain where
  apply x := ⟨⟨(x.val.1, x.val.2.val), x.property⟩, x.val.2.property⟩
  natural _ _ := rfl

private def hornNameBack : Simplicial.Map (hornImage f horn base).domain
    (pullback f ((SignatureSimplicialHorn.inclusion horn).thenMap base)) where
  apply x := ⟨(x.val.val.1, ⟨x.val.val.2, x.property⟩), x.val.property⟩
  natural _ _ := rfl

set_option maxHeartbeats 1200000 in
/-- The pullback of an actual horn inclusion is inverted if all
    original simplex changes inside its base simplex are inverted.
    This is the finite gluing step of the simplicial sharp-map test. -/
def realizedHorn (localChanges : LocalChanges f base) :
    Inverse (nativeRealization.functor.map
      (pullMap f (SignatureSimplicialHorn.inclusion horn) (g := (SignatureSimplicialHorn.inclusion horn).thenMap base) rfl)) := by
  let vertex := vertexInFull f base horn.missing
  let source := vertexFull f horn base
  let target := faceImage f horn base
  let indices := everyFace horn
  let keeps := vertex_stays f horn base
  let allVertex : Subobject (vertexFibre f base horn.missing) :=
    ⟨fun _ => True, fun _ _ _ => trivial⟩
  let hornKept : SignatureSimplicialFiniteUnion.Preserves vertex allVertex (hornImage f horn base) :=
    fun x _ => (hornImage_iff f horn base (vertex.apply x)).mp
      ((finiteUnion_iff target indices (vertex.apply x)).mpr
        (let j := Classical.choose (List.exists_mem_of_ne_nil (everyFace horn) (everyFace_nonempty horn))
         ⟨j, Classical.choose_spec (List.exists_mem_of_ne_nil (everyFace horn) (everyFace_nonempty horn)), keeps j x trivial⟩))
  have intersections (sub : List (FaceIndex horn)) (_nonempty : sub ≠ []) (_inside : ∀ j ∈ sub, j ∈ indices) :
      Inverse (nativeRealization.functor.map (restrictMap vertex (keepsFiniteIntersection vertex keeps sub))) := by
    let keep : Fin (horn.dim+1) → Prop := fun i => ∀ j ∈ sub, i ≠ j.val
    have contained : keep horn.missing := fun j _ => j.property.symm
    let chart := choose keep ⟨_, contained⟩
    let within : SignatureSimplicialFiniteUnion.Preserves vertex allVertex (retained f base keep) :=
      fun _ _ _ => contained
    have readFaces {rank : Nat} (x : (full f base).grade rank) :
        (retained f base keep).holds x ↔ (finiteIntersection target sub).holds x := by
      rw [finiteIntersection_iff]
      exact ⟨fun h j member i => h i j member, fun h i j member => h j member i⟩
    let collapse : Simplicial.Map allVertex.domain (vertexFibre f base horn.missing) := allVertex.include_
    let expand : Simplicial.Map (vertexFibre f base horn.missing) allVertex.domain :=
      ⟨fun x => ⟨x, trivial⟩, fun _ _ => rfl⟩
    have strict : Inverse (nativeRealization.functor.map collapse) :=
      nativeRealization.strictInverse collapse expand rfl rfl
    have part : Inverse (nativeRealization.functor.map (vertexInFace f base horn.missing contained)) :=
      vertexInFaceInverse f base chart localChanges horn.missing contained
    have comparison : collapse.thenMap (vertexInFace f base horn.missing contained) = restrictMap vertex within := rfl
    have equivalence : Inverse (nativeRealization.functor.map (restrictMap vertex within)) :=
      comparison ▸ nativeRealization.composed strict part
    exact restrictInverseOfIff nativeRealization vertex within (keepsFiniteIntersection vertex keeps sub)
      (fun x => ⟨fun _ => (finiteIntersection_iff source sub x).mpr (fun _ _ => trivial), fun _ => trivial⟩)
      readFaces equivalence
  have pasted := finiteUnionInverse nativeRealization vertex keeps indices intersections
  have inverted := restrictInverseOfIff nativeRealization vertex (keepsFiniteUnion vertex keeps indices) hornKept
    (fun x => ⟨fun _ => trivial, fun _ => (finiteUnion_iff source indices x).mpr
      (let j := Classical.choose (List.exists_mem_of_ne_nil (everyFace horn) (everyFace_nonempty horn))
       ⟨j, Classical.choose_spec (List.exists_mem_of_ne_nil (everyFace horn) (everyFace_nonempty horn)), trivial⟩)⟩)
    (hornImage_iff f horn base) pasted
  let collapse : Simplicial.Map (vertexFibre f base horn.missing) allVertex.domain :=
    ⟨fun x => ⟨x, trivial⟩, fun _ _ => rfl⟩
  let vertexHorn := collapse.thenMap (restrictMap vertex hornKept)
  have toHorn : Inverse (nativeRealization.functor.map vertexHorn) :=
    nativeRealization.composed (nativeRealization.strictInverse collapse allVertex.include_ rfl rfl) inverted
  let r := nativeRealization.functor
  have compare : (vertexHorn.thenMap (hornImage f horn base).include_) = vertex := rfl
  let K := SignatureSimplicialKanHomotopyCategory.category
  have square := (r.map_comp vertexHorn (hornImage f horn base).include_).symm.trans (congrArg r.map compare)
  have hornInverted : Inverse (r.map (hornImage f horn base).include_) :=
    InvertibleSquare.bottom ((K.id_then _).trans square.symm) toHorn (localChanges (vertexOrdinal horn.missing))
      ⟨_, K.id_then _, K.id_then _⟩
  have chartInv : Inverse (r.map (hornName f horn base)) :=
    nativeRealization.strictInverse (hornName f horn base) (hornNameBack f horn base) rfl rfl
  have maps : (hornName f horn base).thenMap (hornImage f horn base).include_ =
      pullMap f (SignatureSimplicialHorn.inclusion horn) (g := (SignatureSimplicialHorn.inclusion horn).thenMap base) rfl := rfl
  exact maps ▸ nativeRealization.composed chartInv hornInverted

end Horn
end
end NatCubical.Glue.Sections.SignatureSimplicialLocalHornPullback
