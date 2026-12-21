import CubicalSignatureSimplicialFibreLiftIndependence

namespace NatCubical.Glue.Sections.SignatureSimplicialFibrePointTransport

open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves.Nerve
  (OrdinalMap constantTime)
open SignatureSimplicialBoundaryProduct (Subobject)
open SignatureSimplicialDependentSections (left pullback)
open SignatureSimplicialFibreLiftIndependence (Lift endpoint endpointHomotopy)
open SignatureSimplicialKanFibrationInversion (EndpointBoundary)
open SignatureSimplicialMappingObject (product)
open SignatureSimplicialRealization (Simplicial)

universe u
noncomputable section

variable {E B : Simplicial.{u}} {p : Simplicial.Map E B}
  {source target : Simplicial.Map Simplicial.Point B} (motion : Simplicial.Homotopy source target)

private abbrev fibre (point : Simplicial.Map Simplicial.Point B) := pullback p point
private abbrev interval := SignatureBisimplicialSkeletalAttachment.representable.{u} 1

private def moving (S : Simplicial.{u}) : Simplicial.Map (product S interval) B :=
  ⟨fun x => motion.value PUnit.unit x.2.down, fun a x => motion.natural a PUnit.unit x.2.down⟩

private def empty (S : Simplicial.{u}) : Subobject S :=
  ⟨fun _ => False, fun _ _ h => h.elim⟩

private theorem point_reads {n : Nat} {point : Simplicial.Map Simplicial.Point B} (x : (fibre (p := p) point).grade n) :
    p.apply x.val.1 = point.apply PUnit.unit := by
  obtain ⟨⟨total, ⟨⟩⟩, exactRead⟩ := x
  exact exactRead

private def request : EndpointBoundary p (empty (fibre (p := p) source)) false where
  base := moving motion _
  cap := left p source
  wall := ⟨fun x => x.1.property.elim, fun _ x => x.1.property.elim⟩
  agrees x := x.property.elim
  capProject x := (point_reads x).trans (motion.zero PUnit.unit).symm
  wallProject x _ := x.property.elim

private def selected (kan : SignatureSimplicialHorn.Kan p) :
    Lift (p := p) (moving motion (fibre (p := p) source)) (left p source) where
  line := (request (p := p) motion).lift kan |>.line
  project := (request (p := p) motion).lift kan |>.project
  lower := (request (p := p) motion).lift kan |>.readsCap

/-- Transport along a specified path of points of the base, by lifting
    that path on the full original source fibre at once. -/
def transport (kan : SignatureSimplicialHorn.Kan p) :
    Simplicial.Map (fibre (p := p) source) (fibre (p := p) target) :=
  endpoint target (fun _ => motion.one PUnit.unit) (selected motion kan)

variable {S : Simplicial.{u}} (start : Simplicial.Map S (fibre (p := p) source))
  (into : Simplicial.Map S (fibre (p := p) target))

private def restricted (kan : SignatureSimplicialHorn.Kan p) :
    Lift (p := p) (moving motion S) (start.thenMap (left p source)) where
  line := ⟨fun x => (selected motion kan).line.apply (start.apply x.1, x.2), fun a x => by
    let lifted := (selected motion kan).line
    exact (congrArg (fun y => lifted.apply (y, interval.restrict a x.2)) (start.natural a x.1)).trans
      (lifted.natural a (start.apply x.1, x.2))⟩
  project := Simplicial.Map.ext fun x =>
    congrArg (fun m => m.apply (start.apply x.1, x.2)) (selected motion kan).project
  lower x := (selected motion kan).lower (start.apply x)

variable (line : Simplicial.Homotopy (start.thenMap (left p source)) (into.thenMap (left p target)))
  (over : ∀ {n : Nat} (x : S.grade n) (time : OrdinalMap n 1),
    p.apply (line.value x time) = motion.value PUnit.unit time)

private def supplied : Lift (p := p) (moving motion S) (start.thenMap (left p source)) where
  line := ⟨fun x => line.value x.1 x.2.down, fun a x => line.natural a x.1 x.2.down⟩
  project := Simplicial.Map.ext fun x => over x.1 x.2.down
  lower := line.zero

private theorem supplied_endpoint :
    endpoint target (fun _ => motion.one PUnit.unit) (supplied motion start into line over) = into := by
  apply Simplicial.Map.ext
  intro n x
  apply Subtype.ext
  refine Prod.ext (line.one x) ?_
  change PUnit.unit = (into.apply x).val.2
  cases (into.apply x).val.2
  rfl

/-- A specified lift of the point motion computes the chosen
    transport up to homotopy inside the actual target fibre. -/
def compares (kan : SignatureSimplicialHorn.Kan p) :
    Simplicial.Homotopy (start.thenMap (transport motion kan)) into := by
  have equal := supplied_endpoint motion start into line over
  let h := endpointHomotopy target (fun _ => motion.one PUnit.unit) (restricted motion start kan)
    (supplied motion start into line over) kan
  exact equal ▸ h

end
end NatCubical.Glue.Sections.SignatureSimplicialFibrePointTransport
