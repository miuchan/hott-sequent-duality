import CubicalSignatureStrictTransportFactorizations

namespace NatCubical.Glue.Sections.SignaturePairedTargetPullbacks

open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open OperationalHypercovers (Pullback)
open RoofLocalization (Functor)
open SignatureStrictTransportFactorizations (PairedPullback Preserved)

universe u

section Basic

variable {C : SortCategory.{u,u}} {X : C.Obj} {Y Z : Bool → C.Obj}
  (target : ∀ i, C.Hom X (Z i)) (changes : ∀ i, C.Hom (Y i) (Z i))
  (first : Pullback (D := C) (target false) (changes false))
  (second : Pullback (D := C) (C.thenDo first.left (target true)) (changes true))

def left : C.Hom second.apex X := C.thenDo second.left first.left

def right (i : Bool) : C.Hom second.apex (Y i) :=
  match i with
  | false => C.thenDo second.left first.right
  | true => second.right

theorem square (i : Bool) :
    C.thenDo (left target changes first second) (target i) =
      C.thenDo (right target changes first second i) (changes i) := by
  cases i
  · exact (C.assoc _ _ _).trans
      ((congrArg (C.thenDo second.left) first.square).trans (C.assoc _ _ _).symm)
  · exact (C.assoc _ _ _).trans second.square

variable {E : C.Obj} (f : C.Hom E X) (legs : ∀ i, C.Hom E (Y i))
  (fits : ∀ i, C.thenDo f (target i) = C.thenDo (legs i) (changes i))

private abbrev firstLift := first.lift f (legs false) (fits false)

private theorem second_fits :
    C.thenDo (firstLift target changes first f legs fits) (C.thenDo first.left (target true)) =
      C.thenDo (legs true) (changes true) :=
  (C.assoc _ _ _).symm.trans
    ((congrArg (fun m => C.thenDo m (target true)) (first.lift_left _ _ _)).trans (fits true))

def lift : C.Hom E second.apex :=
  second.lift (firstLift target changes first f legs fits) (legs true) (second_fits target changes first f legs fits)

theorem lift_left :
    C.thenDo (lift target changes first second f legs fits) (left target changes first second) = f :=
  (C.assoc _ _ _).symm.trans
    ((congrArg (fun m => C.thenDo m first.left) (second.lift_left _ _ _)).trans (first.lift_left _ _ _))

theorem lift_right (i : Bool) :
    C.thenDo (lift target changes first second f legs fits) (right target changes first second i) = legs i := by
  cases i
  · exact (C.assoc _ _ _).symm.trans
      ((congrArg (fun m => C.thenDo m first.right) (second.lift_left _ _ _)).trans (first.lift_right _ _ _))
  · exact second.lift_right _ _ _

theorem unique (candidate : C.Hom E second.apex)
    (commutesLeft : C.thenDo candidate (left target changes first second) = f)
    (commutesRight : ∀ i, C.thenDo candidate (right target changes first second i) = legs i) :
    candidate = lift target changes first second f legs fits := by
  apply second.unique
  · exact first.unique _ _ _ _ ((C.assoc _ _ _).trans commutesLeft)
      ((C.assoc _ _ _).trans (commutesRight false))
  · exact commutesRight true

end Basic

section Factorization

variable {C : SortCategory.{u,u}} {Y Z : Bool → C.Obj} {D : SortCategory.{u,u}} {G : Functor C D} {S : D.Obj}
  {routes : ∀ i, D.Hom S (G.obj (Z i))}
  (valid : SignatureStrictTransportFactorizations.Data G S Z routes → Prop)
  (changes : ∀ i, C.Hom (Y i) (Z i))
  (x : (SignatureStrictTransportFactorizations.category valid).Obj)
  (first : Pullback (x.val.leg false) (changes false))
  (second : Pullback (C.thenDo first.left (x.val.leg true)) (changes true))

def packet : PairedPullback valid changes x where
  apex := second.apex
  pr := left x.val.leg changes first second
  toTargets := right x.val.leg changes first second
  commute := square x.val.leg changes first second
  lift := lift x.val.leg changes first second
  lift_pr := lift_left x.val.leg changes first second
  lift_target := lift_right x.val.leg changes first second
  unique := unique x.val.leg changes first second

/-- Stating preservation with literal apex and projections keeps the
    arrows to both new targets visible to subsequent checks. -/
structure Reads {A B C₀ : C.Obj} {a : C.Hom A C₀} {b : C.Hom B C₀}
    (raw : Pullback (D := C) a b) where
  lift {E : D.Obj} (f : D.Hom E (G.obj A)) (g : D.Hom E (G.obj B)) :
    D.thenDo f (G.map a) = D.thenDo g (G.map b) → D.Hom E (G.obj raw.apex)
  left {E : D.Obj} (f : D.Hom E (G.obj A)) (g : D.Hom E (G.obj B)) (agrees) :
    D.thenDo (lift f g agrees) (G.map raw.left) = f
  right {E : D.Obj} (f : D.Hom E (G.obj A)) (g : D.Hom E (G.obj B)) (agrees) :
    D.thenDo (lift f g agrees) (G.map raw.right) = g
  unique {E : D.Obj} (f : D.Hom E (G.obj A)) (g : D.Hom E (G.obj B)) (agrees) (other) :
    D.thenDo other (G.map raw.left) = f → D.thenDo other (G.map raw.right) = g → other = lift f g agrees

private def Reads.cone {A B C₀ : C.Obj} {a : C.Hom A C₀} {b : C.Hom B C₀}
    {raw : Pullback (D := C) a b} (data : Reads (G := G) raw) : Pullback (G.map a) (G.map b) where
  apex := G.obj raw.apex
  left := G.map raw.left
  right := G.map raw.right
  square := (G.map_comp _ _).symm.trans ((congrArg G.map raw.square).trans (G.map_comp _ _))
  lift := data.lift
  lift_left := data.left
  lift_right := data.right
  unique := data.unique

variable (firstReads : Reads (G := G) first) (secondReads : Reads (G := G) second)


private def secondOnD :
    Pullback (D := D) (D.thenDo firstReads.cone.left (G.map (x.val.leg true))) (G.map (changes true)) where
  apex := G.obj second.apex
  left := G.map second.left
  right := G.map second.right
  square := (congrArg (D.thenDo (G.map second.left)) (G.map_comp _ _).symm).trans secondReads.cone.square
  lift f g agrees := secondReads.lift f g ((congrArg (D.thenDo f) (G.map_comp _ _)).trans agrees)
  lift_left f g agrees := secondReads.left f g ((congrArg (D.thenDo f) (G.map_comp _ _)).trans agrees)
  lift_right f g agrees := secondReads.right f g ((congrArg (D.thenDo f) (G.map_comp _ _)).trans agrees)
  unique f g agrees := secondReads.unique f g ((congrArg (D.thenDo f) (G.map_comp _ _)).trans agrees)

private abbrev combined := secondOnD valid changes x first second firstReads secondReads

private theorem left_read :
    left (fun i => G.map (x.val.leg i)) (fun i => G.map (changes i)) firstReads.cone
      (combined valid changes x first second firstReads secondReads) =
    G.map ((packet valid changes x first second).pr) :=
  (G.map_comp _ _).symm

private theorem right_read (i : Bool) :
    right (fun i => G.map (x.val.leg i)) (fun i => G.map (changes i)) firstReads.cone
      (combined valid changes x first second firstReads secondReads) i =
    G.map ((packet valid changes x first second).toTargets i) := by
  cases i
  · exact (G.map_comp _ _).symm
  · rfl

def preserved : Preserved valid changes x (packet valid changes x first second) where
  lift := lift (fun i => G.map (x.val.leg i)) (fun i => G.map (changes i))
    firstReads.cone (combined valid changes x first second firstReads secondReads)
  lift_pr f legs fits := (congrArg (D.thenDo _) (left_read valid changes x first second firstReads secondReads).symm).trans
    (lift_left (fun i => G.map (x.val.leg i)) (fun i => G.map (changes i))
      firstReads.cone (combined valid changes x first second firstReads secondReads) f legs fits)
  lift_target f legs fits i := (congrArg (D.thenDo _) (right_read valid changes x first second firstReads secondReads i).symm).trans
    (lift_right (fun i => G.map (x.val.leg i)) (fun i => G.map (changes i))
      firstReads.cone (combined valid changes x first second firstReads secondReads) f legs fits i)
  unique f legs fits other readFirst readLast := unique
    (fun i => G.map (x.val.leg i)) (fun i => G.map (changes i))
    firstReads.cone (combined valid changes x first second firstReads secondReads) f legs fits other
    ((congrArg (D.thenDo other) (left_read valid changes x first second firstReads secondReads)).trans readFirst)
    (fun i => (congrArg (D.thenDo other) (right_read valid changes x first second firstReads secondReads i)).trans (readLast i))

end Factorization
end NatCubical.Glue.Sections.SignaturePairedTargetPullbacks
