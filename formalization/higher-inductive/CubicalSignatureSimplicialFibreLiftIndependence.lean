import CubicalSignatureSimplicialNamedHomotopyFibre
import CubicalSignatureSimplicialFibreFromBaseVertex

namespace NatCubical.Glue.Sections.SignatureSimplicialFibreLiftIndependence

open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves.Nerve
  (OrdinalMap constantTime)
open SignatureSimplicialRealization (Simplicial)
open SignatureSimplicialRealization.Simplicial (Homotopy)
open SignatureSimplicialHomotopyCategory.Homotopy (precompose postcompose)
open SignatureSimplicialBoundaryProduct (Subobject)
open SignatureSimplicialDependentSections (pullback)
open SignatureSimplicialKanFibrationInversion (EndpointBoundary homotopyMap)
open SignatureSimplicialMappingObject (product)

universe u

noncomputable section

local notation "Δ¹" => SignatureBisimplicialSkeletalAttachment.representable 1

variable {D E B : Simplicial.{u}} {p : Simplicial.Map E B}

/-- A lift of the prescribed entire motion with its starting map fixed. -/
structure Lift (base : Simplicial.Map (product D Δ¹) B) (cap : Simplicial.Map D E) where
  line : Simplicial.Map (product D Δ¹) E
  project : line.thenMap p = base
  lower : ∀ {n} (x : D.grade n), line.apply (x, ⟨constantTime n false⟩) = cap.apply x

variable {base : Simplicial.Map (product D Δ¹) B} {cap : Simplicial.Map D E}
  (point : Simplicial.Map Simplicial.Point B)
  (upper : ∀ {n} (x : D.grade n), base.apply (x, ⟨constantTime n true⟩) = point.apply PUnit.unit)

def endpoint (choice : Lift (p := p) base cap) : Simplicial.Map D (pullback p point) where
  apply x := ⟨(choice.line.apply (x, ⟨constantTime _ true⟩), PUnit.unit),
    (congrArg (fun map => map.apply (x, ⟨constantTime _ true⟩)) choice.project).trans (upper x)⟩
  natural a x := Subtype.ext (Prod.ext (choice.line.natural a (x, ⟨constantTime _ true⟩)) rfl)

private def wall (D : Simplicial.{u}) : Subobject (product D Δ¹) where
  holds x := ∃ side, x.2.down = constantTime _ side
  restrict a _ named := named.elim (fun side reads => ⟨side, congrArg a.comp reads⟩)

private def side {n : Nat} (x : (wall D).domain.grade n) : Bool :=
  Classical.choose x.property

private theorem side_reads {n : Nat} (x : (wall D).domain.grade n) :
    x.val.2.down = constantTime n (side x) :=
  Classical.choose_spec x.property

private theorem side_unique {n : Nat} (x : (wall D).domain.grade n) (written : Bool)
    (reads : x.val.2.down = constantTime n written) : side x = written := by
  have same := congrArg (fun (a : OrdinalMap n 1) => a.value 0) ((side_reads x).symm.trans reads)
  cases left : side x <;> cases written <;> simp [left, constantTime] at same ⊢

private theorem side_natural {m n : Nat} (a : OrdinalMap m n) (x : (wall D).domain.grade n) :
    side ((wall D).domain.restrict a x) = side x :=
  side_unique _ _ (congrArg a.comp (side_reads x))

variable (first next : Lift (p := p) base cap)

private def choose : Bool → Lift (p := p) base cap
  | false => first
  | true => next

private def walls : Simplicial.Map (product (wall D).domain Δ¹) E where
  apply x := (choose first next (side x.1)).line.apply (x.1.val.1, x.2)
  natural a x := by
    change (choose first next (side ((wall D).domain.restrict a x.1))).line.apply
        (D.restrict a x.1.val.1, Δ¹.restrict a x.2) =
      E.restrict a ((choose first next (side x.1)).line.apply (x.1.val.1, x.2))
    rw [side_natural a x.1]
    exact (choose first next (side x.1)).line.natural a (x.1.val.1, x.2)

private def square : EndpointBoundary p (wall D) false where
  base := ⟨fun x => base.apply (x.1.1, x.2), fun a x => base.natural a (x.1.1, x.2)⟩
  cap := ⟨fun x => cap.apply x.1, fun a x => cap.natural a x.1⟩
  wall := walls first next
  agrees x := (choose first next (side x)).lower x.val.1
  capProject x :=
    (congrArg p.apply (first.lower x.1)).symm.trans
      (congrArg (fun map => map.apply (x.1, ⟨constantTime _ false⟩)) first.project)
  wallProject x time := congrArg (fun map => map.apply (x.val.1, ⟨time⟩))
    (choose first next (side x)).project

/-- Two lifts of the same motion with the same starting map give
    simplicially homotopic maps into the actual fibre over its endpoint. -/
def endpointHomotopy (kan : SignatureSimplicialHorn.Kan p) :
    Homotopy (endpoint point upper first) (endpoint point upper next) := by
  let filled := (square first next).lift kan
  refine ⟨fun x time => ⟨(filled.line.apply ((x, ⟨time⟩), ⟨constantTime _ true⟩), PUnit.unit),
    (congrArg (fun map => map.apply ((x, ⟨time⟩), ⟨constantTime _ true⟩)) filled.project).trans (upper x)⟩,
    ?_, ?_, ?_⟩
  · intro n x
    apply Subtype.ext
    refine Prod.ext ?_ rfl
    let named : (wall D).domain.grade n := ⟨(x, ⟨constantTime n false⟩), ⟨false, rfl⟩⟩
    exact (filled.readsWall named (constantTime n true)).trans
      (congrArg (fun sign => (choose first next sign).line.apply (x, ⟨constantTime n true⟩))
        (side_unique named false rfl))
  · intro n x
    apply Subtype.ext
    refine Prod.ext ?_ rfl
    let named : (wall D).domain.grade n := ⟨(x, ⟨constantTime n true⟩), ⟨true, rfl⟩⟩
    exact (filled.readsWall named (constantTime n true)).trans
      (congrArg (fun sign => (choose first next sign).line.apply (x, ⟨constantTime n true⟩))
        (side_unique named true rfl))
  · intro m n a x time
    exact Subtype.ext (Prod.ext (filled.line.natural a ((x, ⟨time⟩), ⟨constantTime n true⟩)) rfl)

section Named

open SignatureSimplicialNamedHomotopyFibre
  (projection boundary pathFactor liftMotion enterFibre completed)
open SignatureSimplicialKanHomotopyCategory (unit)
open SignatureSimplicialHornCompletion (right_kan)
open SignatureSimplicialFibreFromBaseVertex (strictToHomotopy)

variable {D E B S : Simplicial.{u}} (f : Simplicial.Map E B)
  (point : Simplicial.Map Simplicial.Point B) (enter : Simplicial.Map D E)
  (motion : Homotopy (enter.thenMap f) ((Simplicial.point D).thenMap point))

private def chosenLift :
    Lift (p := projection f) (homotopyMap (postcompose motion (unit B))) (enter.thenMap (pathFactor f)) where
  line := (liftMotion f point enter motion).line
  project := (liftMotion f point enter motion).project
  lower := (liftMotion f point enter motion).readsCap

private theorem namedUpper {n : Nat} (x : D.grade n) :
    (homotopyMap (postcompose motion (unit B))).apply (x, ⟨constantTime n true⟩) =
      (boundary point).apply PUnit.unit :=
  (postcompose motion (unit B)).one x

private def liftPrecompose (before : Simplicial.Map S D) :
    Lift (p := projection f) (homotopyMap (postcompose (precompose motion before) (unit B)))
      ((before.thenMap enter).thenMap (pathFactor f)) where
  line := ⟨fun x => (chosenLift f point enter motion).line.apply (before.apply x.1, x.2), fun a x => by
    let lifted := (chosenLift f point enter motion).line
    exact (congrArg (fun y => lifted.apply (y, Δ¹.restrict a x.2)) (before.natural a x.1)).trans
      (lifted.natural a (before.apply x.1, x.2))⟩
  project := Simplicial.Map.ext fun x =>
    congrArg (fun map => map.apply (before.apply x.1, x.2)) (chosenLift f point enter motion).project
  lower x := (chosenLift f point enter motion).lower (before.apply x)

/-- The chosen named fibre comparison commutes up to a homotopy
    inside the actual fibre with arbitrary precomposition of its cone. -/
def enter_precompose (before : Simplicial.Map S D) :
    Homotopy (before.thenMap (enterFibre f point enter motion))
      (enterFibre f point (before.thenMap enter) (precompose motion before)) :=
  endpointHomotopy (boundary point) (namedUpper f point (before.thenMap enter) (precompose motion before))
    (liftPrecompose f point enter motion before)
    (chosenLift f point (before.thenMap enter) (precompose motion before))
    (right_kan (completed f))

variable (agrees : enter.thenMap f = (Simplicial.point D).thenMap point)

def stationaryMotion : Homotopy (enter.thenMap f) ((Simplicial.point D).thenMap point) where
  value x _ := (enter.thenMap f).apply x
  zero _ := rfl
  one x := congrArg (fun map => map.apply x) agrees
  natural a x _ := (enter.thenMap f).natural a x

private def strictCone : Simplicial.Map D (pullback f point) where
  apply x := ⟨(enter.apply x, PUnit.unit), congrArg (fun map => map.apply x) agrees⟩
  natural a x := Subtype.ext (Prod.ext (enter.natural a x) rfl)

private def stationaryLift :
    Lift (p := projection f) (homotopyMap (postcompose (stationaryMotion f point enter agrees) (unit B)))
      (enter.thenMap (pathFactor f)) where
  line := ⟨fun x => (enter.thenMap (pathFactor f)).apply x.1, fun a x =>
    (enter.thenMap (pathFactor f)).natural a x.1⟩
  project := Simplicial.Map.ext fun x =>
    congrArg (fun map => map.apply (enter.apply x.1))
      (SignatureSimplicialHornCompletion.factorizes (completed f))
  lower _ := rfl

/-- For a strictly commuting cone, its named homotopy-fibre comparison
    agrees up to homotopy with the canonical strict-fibre comparison. -/
def enter_stationary :
    Homotopy ((strictCone f point enter agrees).thenMap (strictToHomotopy f point))
      (enterFibre f point enter (stationaryMotion f point enter agrees)) :=
  endpointHomotopy (boundary point) (namedUpper f point enter (stationaryMotion f point enter agrees))
    (stationaryLift f point enter agrees) (chosenLift f point enter (stationaryMotion f point enter agrees))
    (right_kan (completed f))

end Named
end
end NatCubical.Glue.Sections.SignatureSimplicialFibreLiftIndependence
