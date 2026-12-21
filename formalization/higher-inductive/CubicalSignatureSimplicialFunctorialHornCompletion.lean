import CubicalSignatureSimplicialFibrantReduction

namespace NatCubical.Glue.Sections.SignatureSimplicialFunctorialHornCompletion

open SignatureSimplicialRealization (Simplicial)
open SignatureSimplicialHornCompletion (Over stages chain replaced left right)
open SignatureSimplicialSequence (Chain)
open SignatureSimplicialKanHomotopyCategory (KanComplex complete unit completeMap_reads extension_unique)
open SignatureSimplicialKanRealization (evaluation)
open SignatureSimplicialCompletionCylinder (fromBasicProducts)
open SignatureSimplicialHornGridAttachment (basicProducts)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization
  (Functor)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves.Nerve
  (OrdinalMap)

universe u

noncomputable section

variable {A B C : Simplicial.{u}}

/-- A strict map of the original relative lifting problems over a
    specified base map. -/
structure Move {X : Over A} {Y : Over B} (base : Simplicial.Map A B) where
  total : Simplicial.Map X.carrier Y.carrier
  reads : total.thenMap Y.projection = X.projection.thenMap base

namespace Move

variable {X : Over A} {Y : Over B} {Z : Over C} {a : Simplicial.Map A B} {b : Simplicial.Map B C}

theorem ext {f g : Move (X := X) (Y := Y) a} (same : f.total = g.total) : f = g := by
  cases f
  cases g
  cases same
  rfl

def identity (X : Over A) : Move (X := X) (Y := X) (Simplicial.Map.identity A) :=
  ⟨Simplicial.Map.identity X.carrier, rfl⟩

def thenDo (f : Move (X := X) (Y := Y) a) (g : Move (X := Y) (Y := Z) b) :
    Move (X := X) (Y := Z) (a.thenMap b) :=
  ⟨f.total.thenMap g.total,
    (congrArg f.total.thenMap g.reads).trans (congrArg (·.thenMap b) f.reads)⟩

variable (f : Move (X := X) (Y := Y) a)

def horn (ticket : X.HornSquare) : Y.HornSquare :=
  ⟨ticket.1, ⟨ticket.2.top.thenMap f.total, ticket.2.bottom.thenMap a,
    (congrArg ticket.2.top.thenMap f.reads).trans (congrArg (·.thenMap a) ticket.2.commutes)⟩⟩

private def nextPoint {n : Nat} : X.next.carrier.grade n → Y.next.carrier.grade n
  | .inl x => .inl (f.total.apply x)
  | .inr cell => .inr ⟨f.horn cell.index, cell.value, cell.outside⟩

private theorem next_put {n : Nat} (ticket : X.HornSquare)
    (point : (X.hornCells.cell ticket).grade n) :
    f.nextPoint (X.hornCells.put ticket point) = Y.hornCells.put (f.horn ticket) point := by
  by_cases inside : (X.hornCells.boundary ticket).holds point
  · rw [X.hornCells.put_inside ticket point inside, Y.hornCells.put_inside (f.horn ticket) point inside]
    rfl
  · rw [X.hornCells.put_outside ticket point inside, Y.hornCells.put_outside (f.horn ticket) point inside]
    rfl

/-- In the successor stage, every original horn generator maps to its
    actual image lifting square, with the same rank and missing face. -/
def next : Move (X := X.next) (Y := Y.next) a where
  total := ⟨f.nextPoint, fun shape x => by
    cases x with
    | inl x => exact congrArg Sum.inl (f.total.natural shape x)
    | inr cell => exact f.next_put cell.index ((X.hornCells.cell cell.index).restrict shape cell.value)⟩
  reads := by
    apply Simplicial.Map.ext
    intro n x
    cases x with
    | inl x => exact congrArg (fun map => map.apply x) f.reads
    | inr _ => rfl

theorem next_step : X.step.thenMap f.next.total = f.total.thenMap Y.step := rfl

theorem next_identity (X : Over A) : (identity X).next = identity X.next := by
  apply ext
  apply Simplicial.Map.ext
  intro n x
  cases x with
  | inl _ => rfl
  | inr cell =>
    cases cell
    rfl

theorem next_comp (g : Move (X := Y) (Y := Z) b) : (f.thenDo g).next = f.next.thenDo g.next := by
  apply ext
  apply Simplicial.Map.ext
  intro n x
  cases x <;> rfl

end Move

variable {D E F : Simplicial.{u}}
  {p : Simplicial.Map D A} {q : Simplicial.Map E B} {r : Simplicial.Map F C}
  {a : Simplicial.Map A B} {b : Simplicial.Map B C}

def moveStages (f : Move (X := stages p 0) (Y := stages q 0) a) :
    ∀ k, Move (X := stages p k) (Y := stages q k) a
  | 0 => f
  | k+1 => (moveStages f k).next

private def mapCone (f : Move (X := stages p 0) (Y := stages q 0) a) : (chain p).Cocone (replaced q) where
  stage k := (moveStages f k).total.thenMap ((chain q).inclusion k)
  step k := by
    exact (congrArg (·.thenMap ((chain q).inclusion (k+1))) (moveStages f k).next_step).trans
      (congrArg (moveStages f k).total.thenMap ((chain q).inclusion_step k))

/-- Strict comparison of the actual relative horn completions of a
    commuting square. The map uses no choices of representative or lift. -/
def map (f : Move (X := stages p 0) (Y := stages q 0) a) : Simplicial.Map (replaced p) (replaced q) :=
  (mapCone f).glue

theorem map_congr {other : Simplicial.Map A B} {f : Move (X := stages p 0) (Y := stages q 0) a}
    {g : Move (X := stages p 0) (Y := stages q 0) other}
    (base : a = other) (total : f.total = g.total) : map f = map g := by
  cases base
  exact congrArg map (Move.ext total)

theorem map_reads (f : Move (X := stages p 0) (Y := stages q 0) a) (k : Nat) :
    ((chain p).inclusion k).thenMap (map f) = (moveStages f k).total.thenMap ((chain q).inclusion k) :=
  (mapCone f).glue_reads k

theorem map_left (f : Move (X := stages p 0) (Y := stages q 0) a) :
    (left p).thenMap (map f) = f.total.thenMap (left q) :=
  map_reads f 0

theorem map_right (f : Move (X := stages p 0) (Y := stages q 0) a) :
    (map f).thenMap (right q) = (right p).thenMap a := by
  apply (chain p).ext
  intro k
  change (((chain p).inclusion k).thenMap (map f)).thenMap (right q) =
    (((chain p).inclusion k).thenMap (right p)).thenMap a
  rw [map_reads f k, (SignatureSimplicialHornCompletion.projectionCone p).glue_reads]
  change (moveStages f k).total.thenMap (((chain q).inclusion k).thenMap (right q)) =
    (stages p k).projection.thenMap a
  rw [(SignatureSimplicialHornCompletion.projectionCone q).glue_reads]
  exact (moveStages f k).reads

private theorem stages_identity (p : Simplicial.Map D A) (k : Nat) :
    moveStages (Move.identity (stages p 0)) k = Move.identity (stages p k) := by
  induction k with
  | zero => rfl
  | succ k before => exact (congrArg Move.next before).trans (Move.next_identity _)

theorem map_identity (p : Simplicial.Map D A) :
    map (Move.identity (stages p 0)) = Simplicial.Map.identity (replaced p) := by
  apply (chain p).ext
  intro k
  rw [map_reads, stages_identity]
  rfl

private theorem stages_comp (f : Move (X := stages p 0) (Y := stages q 0) a)
    (g : Move (X := stages q 0) (Y := stages r 0) b) (k : Nat) :
    moveStages (f.thenDo g) k = (moveStages f k).thenDo (moveStages g k) := by
  induction k with
  | zero => rfl
  | succ k before => exact (congrArg Move.next before).trans (Move.next_comp _ _)

theorem map_comp (f : Move (X := stages p 0) (Y := stages q 0) a)
    (g : Move (X := stages q 0) (Y := stages r 0) b) :
    map (f.thenDo g) = (map f).thenMap (map g) := by
  apply (chain p).ext
  intro k
  change ((chain p).inclusion k).thenMap (map (f.thenDo g)) = (((chain p).inclusion k).thenMap (map f)).thenMap (map g)
  rw [map_reads, map_reads, stages_comp]
  change (moveStages f k).total.thenMap ((moveStages g k).total.thenMap ((chain r).inclusion k)) =
    (moveStages f k).total.thenMap (((chain q).inclusion k).thenMap (map g))
  rw [map_reads]

section Absolute

private def pointMove (f : Simplicial.Map A B) :
    Move (X := stages (Simplicial.point A) 0) (Y := stages (Simplicial.point B) 0)
      (Simplicial.Map.identity Simplicial.Point) :=
  ⟨f, rfl⟩

def completeStrict (f : Simplicial.Map A B) : Simplicial.Map (complete A).val (complete B).val :=
  map (pointMove f)

theorem completeStrict_reads (f : Simplicial.Map A B) :
    (unit A).thenMap (completeStrict f) = f.thenMap (unit B) :=
  map_left (pointMove f)

/-- The original Kan completion objects now form a strict functor
    before passing to the homotopy quotient. -/
def strictCompletion : Functor Simplicial.category.{u} SignatureSimplicialKanHomotopyCategory.simplicial.{u} where
  obj := complete
  map := completeStrict
  map_id X := map_identity (Simplicial.point X)
  map_comp f g := map_comp (pointMove f) (pointMove g)

theorem strictCompletion_realized :
    strictCompletion.comp SignatureSimplicialKanHomotopyCategory.quotient = evaluation :=
  Functor.ext_pointwise (fun _ => rfl) (fun f => heq_of_eq
    (extension_unique (fromBasicProducts basicProducts) _ _
      ((completeStrict_reads f).trans (completeMap_reads f).symm)))

end Absolute
end
end NatCubical.Glue.Sections.SignatureSimplicialFunctorialHornCompletion
