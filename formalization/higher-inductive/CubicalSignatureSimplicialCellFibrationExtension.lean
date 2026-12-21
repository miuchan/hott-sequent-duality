import CubicalSignatureSimplicialSingleHornExtension
import CubicalSignatureSimplicialCellAttachment

namespace NatCubical.Glue.Sections.SignatureSimplicialCellFibrationExtension

open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Inverse)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves.Nerve (OrdinalMap)
open SignatureSimplicialRealization (Simplicial)
open SignatureSimplicialBoundaryProduct (Subobject)
open SignatureSimplicialCellAttachment (Family)
open SignatureSimplicialFiltrationLifting (Square Filler)
open SignatureSimplicialDependentSections (pullback left right)
open SignatureSimplicialTrivialExtension (Extension)
open SignatureSimplicialHornFrobenius (inverseImage)
open SignatureSimplicialMappingObject (sample)

universe u
noncomputable section

variable {A E : Simplicial.{u}} {I : Type u} (F : Family A I) (p : Simplicial.Map E A)
  (cells : ∀ i, Extension (F.boundary i).include_ (right p (F.attach i)))

private abbrev cellBoundary (i : I) := inverseImage (cells i).projection (F.boundary i)

private def nameBoundary (i : I) : Simplicial.Map (cellBoundary F p cells i).domain
    (pullback (F.boundary i).include_ (cells i).projection) :=
  ⟨fun y => ⟨(⟨(cells i).projection.apply y.val, y.property⟩, y.val), rfl⟩,
    fun a y => Subtype.ext (Prod.ext (Subtype.ext ((cells i).projection.natural a y.val)) rfl)⟩

private def readBoundary (i : I) : Simplicial.Map (cellBoundary F p cells i).domain (pullback p (F.attach i)) :=
  (nameBoundary F p cells i).thenMap (cells i).onto.inv

private theorem readBoundary_reads (i : I) {d : Nat} (y : (cellBoundary F p cells i).domain.grade d) :
    ((readBoundary F p cells i).apply y).val.2 = ⟨(cells i).projection.apply y.val, y.property⟩ := by
  let data := cells i
  let named := (nameBoundary F p cells i).apply y
  have sectionReads := congrArg (fun m => (m.apply named).val.1) data.onto.inv_forward
  exact (congrArg (fun m => m.apply (data.onto.inv.apply named)) data.reads).symm.trans sectionReads

private theorem readBoundary_injective (i : I) {d : Nat} :
    Function.Injective ((readBoundary F p cells i).apply (n := d)) := by
  intro x y same
  let data := cells i
  have reenter (point : (cellBoundary F p cells i).domain.grade d) :
      (data.into.apply ((readBoundary F p cells i).apply point)).val.2 = point.val :=
    congrArg (fun m => (m.apply ((nameBoundary F p cells i).apply point)).val.2) data.onto.inv_forward
  exact Subtype.ext ((reenter x).symm.trans ((congrArg (fun value => (data.into.apply value).val.2) same).trans (reenter y)))

private def readBoundaryBack (i : I) : Simplicial.Map (pullback p (F.attach i)) (cellBoundary F p cells i).domain where
  apply point :=
    let named := (cells i).into.apply point
    ⟨named.val.2, Eq.mp (congrArg (F.boundary i).holds named.property) named.val.1.property⟩
  natural a point := Subtype.ext (congrArg (fun x => x.val.2) ((cells i).into.natural a point))

private theorem readBoundaryBack_read (i : I) {d : Nat} (point : (pullback p (F.attach i)).grade d) :
    (readBoundary F p cells i).apply ((readBoundaryBack F p cells i).apply point) = point := by
  let data := cells i
  have named : (nameBoundary F p cells i).apply ((readBoundaryBack F p cells i).apply point) = data.into.apply point :=
    Subtype.ext (Prod.ext (Subtype.ext (data.into.apply point).property.symm) rfl)
  exact (congrArg data.onto.inv.apply named).trans (congrArg (fun m => m.apply point) data.onto.forward_inv)

/-- Assemble a new total space by attaching the chosen strict extensions
    of the original total space on the attaching boundaries. -/
def totalFamily : Family E I where
  cell i := (cells i).total
  boundary := cellBoundary F p cells
  attach i := (readBoundary F p cells i).thenMap (left p (F.attach i))

private def projectCells : Simplicial.Map (totalFamily F p cells).cells F.cells :=
  Simplicial.sumMap fun i => (cells i).projection

private theorem attaches (i : I) {d : Nat} (point : ((totalFamily F p cells).boundary i).domain.grade d) :
    p.apply (((totalFamily F p cells).attach i).apply point) = (F.attach i).apply ⟨(cells i).projection.apply point.val, point.property⟩ :=
  ((readBoundary F p cells i).apply point).property.trans (congrArg (F.attach i).apply (readBoundary_reads F p cells i point))

private theorem glueAgrees : (totalFamily F p cells).attachingMap.thenMap (p.thenMap F.oldInclusion) =
    (totalFamily F p cells).boundaryInclusion.thenMap ((projectCells F p cells).thenMap F.cellInclusion) :=
  Simplicial.Map.ext fun ⟨i, point⟩ =>
    (congrArg Sum.inl (attaches F p cells i point)).trans (F.put_inside i ((cells i).projection.apply point.val) point.property).symm

/-- The assembled projection to the ordinary base attachment. -/
def projection : Simplicial.Map (totalFamily F p cells).attachment F.attachment :=
  (totalFamily F p cells).glue (p.thenMap F.oldInclusion) ((projectCells F p cells).thenMap F.cellInclusion) (glueAgrees F p cells)

private theorem projection_put (i : I) {d : Nat} (x : (cells i).total.grade d) :
    (projection F p cells).apply ((totalFamily F p cells).put i x) = F.put i ((cells i).projection.apply x) :=
  congrArg (fun map : Simplicial.Map (totalFamily F p cells).cells F.attachment => map.apply ⟨i, x⟩)
    (((totalFamily F p cells).pushout).readsRight _ _ (glueAgrees F p cells))

private theorem projection_fresh {d : Nat} (fresh : (totalFamily F p cells).NewSimplex d) :
    (projection F p cells).apply (.inr fresh) = .inr ⟨fresh.index, (cells fresh.index).projection.apply fresh.value, fresh.outside⟩ :=
  (congrArg (projection F p cells).apply
    ((totalFamily F p cells).put_outside fresh.index fresh.value fresh.outside).symm).trans
      ((projection_put F p cells fresh.index fresh.value).trans (F.put_outside fresh.index _ fresh.outside))

private def oldComparison : Simplicial.Map E (pullback F.oldInclusion (projection F p cells)) :=
  ⟨fun x => ⟨(p.apply x, .inl x), rfl⟩, fun a x => Subtype.ext (Prod.ext (p.natural a x) rfl)⟩

private def cellEntry (i : I) : Simplicial.Map (F.cell i) F.attachment :=
  ⟨F.put i, fun a x => (F.put_restrict a i x).symm⟩

private def cellComparison (i : I) : Simplicial.Map (cells i).total (pullback (cellEntry F i) (projection F p cells)) :=
  ⟨fun x => ⟨((cells i).projection.apply x, (totalFamily F p cells).put i x), (projection_put F p cells i x).symm⟩,
    fun a x => Subtype.ext (Prod.ext ((cells i).projection.natural a x) ((totalFamily F p cells).put_restrict a i x).symm)⟩

private def inverseOfGrades {U V : Simplicial.{u}} (f : Simplicial.Map U V)
    (monic : ∀ n, Function.Injective (f.apply (n := n))) (onto : ∀ n, Function.Surjective (f.apply (n := n))) :
    Inverse (E := Simplicial.category) f := by
  let pick {n} (x : V.grade n) := Classical.choose (onto n x)
  have reads {n} (x : V.grade n) : f.apply (pick x) = x := Classical.choose_spec (onto n x)
  let back : Simplicial.Map V U :=
    ⟨pick, fun a point => monic _ ((reads _).trans (((f.natural a (pick point)).trans (congrArg _ (reads point))).symm))⟩
  exact ⟨back, Simplicial.Map.ext fun x => monic _ (reads (f.apply x)), Simplicial.Map.ext reads⟩

private def oldInverse : Inverse (E := Simplicial.category) (oldComparison F p cells) := by
  apply inverseOfGrades
  · intro d x y same
    exact Sum.inl.inj (congrArg (fun z => z.val.2) same)
  · rintro d ⟨⟨x, old | fresh⟩, over⟩
    · exact ⟨old, Subtype.ext (Prod.ext (Sum.inl.inj over).symm rfl)⟩
    · have impossible := over.trans (projection_fresh F p cells fresh)
      change (Sum.inl x : F.Grade d) = _ at impossible
      cases impossible

private theorem cellInjective (i : I) (d : Nat) : Function.Injective ((cellComparison F p cells i).apply (n := d)) := by
  intro x y equal
  let data := cells i
  let G := totalFamily F p cells
  have base : data.projection.apply x = data.projection.apply y := congrArg (fun point => point.val.1) equal
  have same : G.put i x = G.put i y := congrArg (fun point => point.val.2) equal
  by_cases inside : (G.boundary i).holds x
  · have next : (G.boundary i).holds y := Eq.mp (congrArg (F.boundary i).holds base) inside
    rw [G.put_inside i x inside, G.put_inside i y next] at same
    have first := Sum.inl.inj same
    have second := (readBoundary_reads F p cells i ⟨x, inside⟩).trans
      ((Subtype.ext base).trans (readBoundary_reads F p cells i ⟨y, next⟩).symm)
    exact congrArg Subtype.val (readBoundary_injective F p cells i (Subtype.ext (Prod.ext first second)))
  · have next : ¬ (G.boundary i).holds y := fun h => inside (Eq.mpr (congrArg (F.boundary i).holds base) h)
    rw [G.put_outside i x inside, G.put_outside i y next] at same
    cases Sum.inr.inj same
    rfl

private theorem cellSurjective (i : I) (d : Nat) : Function.Surjective ((cellComparison F p cells i).apply (n := d)) := by
  rintro ⟨⟨coordinate, old | fresh⟩, over⟩
  · have reads : F.put i coordinate = .inl (p.apply old) := over
    by_cases inside : (F.boundary i).holds coordinate
    · have tied : p.apply old = (F.attach i).apply ⟨coordinate, inside⟩ :=
        (Sum.inl.inj ((F.put_inside i coordinate inside).symm.trans reads)).symm
      let original : (pullback p (F.attach i)).grade d := ⟨(old, ⟨coordinate, inside⟩), tied⟩
      let boundary := (readBoundaryBack F p cells i).apply original
      have recover := readBoundaryBack_read F p cells i original
      have base : (cells i).projection.apply boundary.val = coordinate :=
        congrArg Subtype.val ((readBoundary_reads F p cells i boundary).symm.trans (congrArg (fun z => z.val.2) recover))
      have total : (totalFamily F p cells).put i boundary.val = .inl old :=
        ((totalFamily F p cells).put_inside i boundary.val boundary.property).trans
          (congrArg (fun z => Sum.inl z.val.1) recover)
      exact ⟨boundary.val, Subtype.ext (Prod.ext base total)⟩
    · have impossible := (F.put_outside i coordinate inside).symm.trans reads
      cases impossible
  · have reads := over.trans (projection_fresh F p cells fresh)
    by_cases inside : (F.boundary i).holds coordinate
    · have impossible := (F.put_inside i coordinate inside).symm.trans reads
      cases impossible
    · have same := Sum.inr.inj ((F.put_outside i coordinate inside).symm.trans reads)
      have indexRead : i = fresh.index := congrArg Family.NewSimplex.index same
      rcases fresh with ⟨j, value, outside⟩
      change i = j at indexRead
      cases indexRead
      have base : coordinate = (cells i).projection.apply value := congrArg (fun x : F.NewSimplex d =>
        (⟨x.index, x.value⟩ : F.cells.grade d)) same |> Sigma.mk.inj |>.2 |> eq_of_heq
      exact ⟨value, Subtype.ext (Prod.ext base.symm ((totalFamily F p cells).put_outside i value outside))⟩

private def cellInverse (i : I) : Inverse (E := Simplicial.category) (cellComparison F p cells i) :=
  inverseOfGrades _ (cellInjective F p cells i) (cellSurjective F p cells i)

private def fillThrough {C : Simplicial.{u}} (bottom : Simplicial.Map C F.attachment) (q : Simplicial.Map X C)
    (kan : SignatureSimplicialHorn.Kan q) (compare : Simplicial.Map X (pullback bottom (projection F p cells)))
    (iso : Inverse (E := Simplicial.category) compare) (compareReads : compare.thenMap (left bottom _) = q)
    (horn : SignatureSimplicialHorn.Shape) (original : Square (SignatureSimplicialHorn.inclusion horn) (projection F p cells))
    (base : Simplicial.Map (SignatureSimplicialHorn.simplex horn) C) (baseReads : base.thenMap bottom = original.bottom) : Filler original := by
  let hornIn := SignatureSimplicialHorn.inclusion horn
  let intoPull : Simplicial.Map (SignatureSimplicialHorn.domain horn) (pullback bottom (projection F p cells)) :=
    ⟨fun point => ⟨(base.apply (hornIn.apply point), original.top.apply point),
      (congrArg (fun map => map.apply (hornIn.apply point)) baseReads).trans
        (congrArg (fun map => map.apply point) original.commutes).symm⟩,
      fun a point => Subtype.ext (Prod.ext ((hornIn.thenMap base).natural a point) (original.top.natural a point))⟩
  have commutes : (intoPull.thenMap iso.inv).thenMap q = hornIn.thenMap base := by
    calc
      (intoPull.thenMap iso.inv).thenMap q =
          (intoPull.thenMap (iso.inv.thenMap compare)).thenMap (left bottom (projection F p cells)) :=
        (congrArg (fun m => (intoPull.thenMap iso.inv).thenMap m) compareReads).symm
      _ = hornIn.thenMap base :=
        congrArg (fun map => (intoPull.thenMap map).thenMap (left bottom (projection F p cells))) iso.inv_forward
  let data := kan horn ⟨intoPull.thenMap iso.inv, base, commutes⟩
  let filler := data.map.thenMap (compare.thenMap (right bottom (projection F p cells)))
  have over : (compare.thenMap (right bottom (projection F p cells))).thenMap (projection F p cells) = q.thenMap bottom := by
    apply Simplicial.Map.ext
    intro d x
    exact (compare.apply x).property.symm.trans (congrArg bottom.apply (congrArg (fun map => map.apply x) compareReads))
  exact ⟨filler, (congrArg (·.thenMap (compare.thenMap (right bottom (projection F p cells)))) data.readsTop).trans
    (congrArg (fun m => (intoPull.thenMap m).thenMap (right bottom (projection F p cells))) iso.inv_forward),
    (congrArg data.map.thenMap over).trans ((congrArg (·.thenMap bottom) data.readsBottom).trans baseReads)⟩

private theorem sample_restrict_map {U V : Simplicial.{u}} (f : Simplicial.Map U V) {n : Nat} (x : U.grade n) :
    sample (f.apply x) = (sample x).thenMap f := Simplicial.Map.ext fun a => (f.natural a.down x).symm

/-- If the actual attaching cells carry strict fibration extensions, the
    whole simultaneous attachment carries one, with exact old restriction. -/
def extendThroughCells (kan : SignatureSimplicialHorn.Kan p) : Extension F.oldInclusion p where
  total := (totalFamily F p cells).attachment
  projection := projection F p cells
  kan := fun horn square => by
    let atTop := square.bottom.apply ⟨OrdinalMap.identity horn.dim⟩
    have actual : sample atTop = square.bottom :=
      Simplicial.Map.ext fun a => (square.bottom.natural a.down ⟨OrdinalMap.identity horn.dim⟩).symm
    cases read : atTop with
    | inl point =>
      have same : (sample point).thenMap F.oldInclusion = square.bottom :=
        (sample_restrict_map F.oldInclusion point).symm.trans ((congrArg sample read).symm.trans actual)
      exact fillThrough F p cells F.oldInclusion p kan (oldComparison F p cells) (oldInverse F p cells) rfl horn square (sample point) same
    | inr fresh =>
      have name : (cellEntry F fresh.index).apply fresh.value = atTop :=
        (F.put_outside fresh.index fresh.value fresh.outside).trans read.symm
      have same : (sample fresh.value).thenMap (cellEntry F fresh.index) = square.bottom :=
        (sample_restrict_map (cellEntry F fresh.index) fresh.value).symm.trans ((congrArg sample name).trans actual)
      exact fillThrough F p cells (cellEntry F fresh.index) (cells fresh.index).projection (cells fresh.index).kan
        (cellComparison F p cells fresh.index) (cellInverse F p cells fresh.index) rfl horn square (sample fresh.value) same
  into := oldComparison F p cells
  onto := oldInverse F p cells
  reads := rfl

end
end NatCubical.Glue.Sections.SignatureSimplicialCellFibrationExtension
