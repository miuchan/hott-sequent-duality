import CubicalSignatureSimplicialRealization

namespace NatCubical.Glue.Sections.SignatureSimplicialFiltrationLifting

open SignatureSimplicialRealization (Simplicial)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves.Nerve
  (OrdinalMap)

universe u

variable {A B E T : Simplicial.{u}}

structure Square (left : Simplicial.Map A B) (right : Simplicial.Map E T) where
  top : Simplicial.Map A E
  bottom : Simplicial.Map B T
  commutes : top.thenMap right = left.thenMap bottom

structure Filler {left : Simplicial.Map A B} {right : Simplicial.Map E T} (square : Square left right) where
  map : Simplicial.Map B E
  readsTop : left.thenMap map = square.top
  readsBottom : map.thenMap right = square.bottom

abbrev Lifts (left : Simplicial.Map A B) (right : Simplicial.Map E T) :=
  ∀ square : Square left right, Filler square

namespace Lifts

variable {C : Simplicial.{u}} {test : Simplicial.Map E T}

def alongInverse (forward : Simplicial.Map A B) (back : Simplicial.Map B A)
    (round : forward.thenMap back = Simplicial.Map.identity A)
    (reads : back.thenMap forward = Simplicial.Map.identity B) : Lifts forward test := fun square =>
  ⟨back.thenMap square.top,
    congrArg (fun map => map.thenMap square.top) round,
    (congrArg back.thenMap square.commutes).trans (congrArg (fun map => map.thenMap square.bottom) reads)⟩

/-- Carry a lift across a commuting square whose top and bottom objects
    are identified by strict simplicial isomorphisms. -/
def acrossIso {E' T' : Simplicial.{u}} {left : Simplicial.Map A B}
    {other : Simplicial.Map E' T'} (lift : Lifts left test)
    (fromE : Simplicial.Map E' E) (toE : Simplicial.Map E E')
    (fromT : Simplicial.Map T' T) (toT : Simplicial.Map T T')
    (roundE : fromE.thenMap toE = Simplicial.Map.identity E')
    (roundT : fromT.thenMap toT = Simplicial.Map.identity T')
    (commute : fromE.thenMap test = other.thenMap fromT)
    (commuteBack : toE.thenMap other = test.thenMap toT) : Lifts left other := fun square => by
  let moved := lift ⟨square.top.thenMap fromE, square.bottom.thenMap fromT,
    (congrArg square.top.thenMap commute).trans (congrArg (fun a => a.thenMap fromT) square.commutes)⟩
  exact ⟨moved.map.thenMap toE,
    (congrArg (fun a => a.thenMap toE) moved.readsTop).trans (congrArg square.top.thenMap roundE),
    (congrArg moved.map.thenMap commuteBack).trans
      ((congrArg (fun a => a.thenMap toT) moved.readsBottom).trans (congrArg square.bottom.thenMap roundT))⟩

def compose {first : Simplicial.Map A B} {second : Simplicial.Map B C}
    (lower : Lifts first test) (upper : Lifts second test) : Lifts (first.thenMap second) test := fun square =>
  let one := lower ⟨square.top, second.thenMap square.bottom, square.commutes⟩
  let two := upper ⟨one.map, square.bottom, one.readsBottom⟩
  ⟨two.map, (congrArg first.thenMap two.readsTop).trans one.readsTop, two.readsBottom⟩

private def summand {I : Type u} (X : I → Simplicial.{u}) (i : I) : Simplicial.Map (X i) (Simplicial.sum X) :=
  ⟨fun x => ⟨i, x⟩, fun _ _ => rfl⟩

def sums {I : Type u} {X Y : I → Simplicial.{u}} (maps : ∀ i, Simplicial.Map (X i) (Y i))
    (lifts : ∀ i, Lifts (maps i) test) : Lifts (Simplicial.sumMap maps) test := fun square => by
  let each (i : I) := lifts i ⟨(summand X i).thenMap square.top, (summand Y i).thenMap square.bottom,
    congrArg (summand X i).thenMap square.commutes⟩
  exact ⟨⟨fun x => (each x.1).map.apply x.2, fun a x => (each x.1).map.natural a x.2⟩,
    Simplicial.Map.ext (fun x => congrArg (fun f : Simplicial.Map (X x.1) E => f.apply x.2) (each x.1).readsTop),
    Simplicial.Map.ext (fun x => congrArg (fun f : Simplicial.Map (Y x.1) T => f.apply x.2) (each x.1).readsBottom)⟩

end Lifts

structure Pushout {L R P : Simplicial.{u}} (left : Simplicial.Map A L) (right : Simplicial.Map A R)
    (fromLeft : Simplicial.Map L P) (fromRight : Simplicial.Map R P) where
  square : left.thenMap fromLeft = right.thenMap fromRight
  glue : ∀ {Q : Simplicial.{u}} (f : Simplicial.Map L Q) (g : Simplicial.Map R Q),
    left.thenMap f = right.thenMap g → Simplicial.Map P Q
  readsLeft : ∀ {Q : Simplicial.{u}} (f : Simplicial.Map L Q) (g : Simplicial.Map R Q)
    (agrees : left.thenMap f = right.thenMap g), fromLeft.thenMap (glue f g agrees) = f
  readsRight : ∀ {Q : Simplicial.{u}} (f : Simplicial.Map L Q) (g : Simplicial.Map R Q)
    (agrees : left.thenMap f = right.thenMap g), fromRight.thenMap (glue f g agrees) = g
  unique : ∀ {Q : Simplicial.{u}} (f g : Simplicial.Map P Q),
    fromLeft.thenMap f = fromLeft.thenMap g → fromRight.thenMap f = fromRight.thenMap g → f = g

namespace Pushout

variable {L R P : Simplicial.{u}} {left : Simplicial.Map A L} {right : Simplicial.Map A R}
  {fromLeft : Simplicial.Map L P} {fromRight : Simplicial.Map R P} (pushout : Pushout left right fromLeft fromRight)

/-- A local lift across a cell induces the lift across its actual
    attachment, retaining the section on the old subpresheaf. -/
def lift (test : Simplicial.Map E T) (localLift : Lifts right test) : Lifts fromLeft test := fun square => by
  have commute : (left.thenMap square.top).thenMap test = right.thenMap (fromRight.thenMap square.bottom) :=
    (congrArg left.thenMap square.commutes).trans (congrArg (fun f => f.thenMap square.bottom) pushout.square)
  let liftOnCell := localLift ⟨left.thenMap square.top, fromRight.thenMap square.bottom, commute⟩
  have agrees : left.thenMap square.top = right.thenMap liftOnCell.map := liftOnCell.readsTop.symm
  let combined := pushout.glue square.top liftOnCell.map agrees
  have leftReads := pushout.readsLeft square.top liftOnCell.map agrees
  have rightReads := pushout.readsRight square.top liftOnCell.map agrees
  exact ⟨combined, leftReads, pushout.unique _ _
    ((congrArg (fun f => f.thenMap test) leftReads).trans square.commutes)
    ((congrArg (fun f => f.thenMap test) rightReads).trans liftOnCell.readsBottom)⟩

end Pushout

/-- An exhaustive ascending sequence of actual subpresheaves. -/
structure Filtration (X : Simplicial.{u}) where
  contains : Nat → ∀ {m : Nat}, X.grade m → Prop
  restrict : ∀ {stage m n} (shape : OrdinalMap m n) (x : X.grade n),
    contains stage x → contains stage (X.restrict shape x)
  grows : ∀ {first last n}, first ≤ last → ∀ (x : X.grade n), contains first x → contains last x
  covers : ∀ {n} (x : X.grade n), ∃ stage, contains stage x

namespace Filtration

variable {X : Simplicial.{u}} (levels : Filtration X)

def stage (k : Nat) : Simplicial.{u} where
  grade n := {x : X.grade n // levels.contains k x}
  restrict a x := ⟨X.restrict a x.1, levels.restrict a x.1 x.2⟩
  ident x := Subtype.ext (X.ident x.1)
  comp a b x := Subtype.ext (X.comp a b x.1)

def includeStage {first last : Nat} (le : first ≤ last) : Simplicial.Map (levels.stage first) (levels.stage last) where
  apply x := ⟨x.1, levels.grows le x.1 x.2⟩
  natural _ _ := rfl

def toOriginal (k : Nat) : Simplicial.Map (levels.stage k) X := ⟨Subtype.val, fun _ _ => rfl⟩

abbrev step (k : Nat) := levels.includeStage (Nat.le_succ k)

structure Family (result : Simplicial.{u}) where
  map : ∀ k, Simplicial.Map (levels.stage k) result
  agrees : ∀ {i j} (le : i ≤ j), (levels.includeStage le).thenMap (map j) = map i

private noncomputable def levelOf {n : Nat} (x : X.grade n) : Nat := Classical.choose (levels.covers x)

private theorem atLevel {n : Nat} (x : X.grade n) : levels.contains (levels.levelOf x) x :=
  Classical.choose_spec (levels.covers x)

namespace Family

variable {result : Simplicial.{u}} (family : levels.Family result)

private theorem value_at_common {n i j k : Nat} (x : X.grade n) (a : levels.contains i x) (b : levels.contains j x)
    (leI : i ≤ k) (leJ : j ≤ k) : (family.map i).apply ⟨x, a⟩ = (family.map j).apply ⟨x, b⟩ := by
  have first := congrArg (fun f : Simplicial.Map (levels.stage i) result => f.apply ⟨x, a⟩) (family.agrees leI)
  have second := congrArg (fun f : Simplicial.Map (levels.stage j) result => f.apply ⟨x, b⟩) (family.agrees leJ)
  exact first.symm.trans second

theorem value_independent {n i j : Nat} (x : X.grade n) (a : levels.contains i x) (b : levels.contains j x) :
    (family.map i).apply ⟨x, a⟩ = (family.map j).apply ⟨x, b⟩ :=
  value_at_common levels family x a b (Nat.le_max_left i j) (Nat.le_max_right i j)

/-- Glue a compatible sequence of maps on the actual union. -/
noncomputable def glue : Simplicial.Map X result where
  apply x := (family.map (levels.levelOf x)).apply ⟨x, levels.atLevel x⟩
  natural a x := (family.value_independent levels _ (levels.atLevel _) (levels.restrict a x (levels.atLevel x))).trans
    ((family.map (levels.levelOf x)).natural a ⟨x, levels.atLevel x⟩)

theorem glue_reads (k : Nat) : (levels.toOriginal k).thenMap (family.glue levels) = family.map k :=
  Simplicial.Map.ext fun x => family.value_independent levels x.1 (levels.atLevel x.1) x.2

theorem glue_unique (f : Simplicial.Map X result) (reads : ∀ k, (levels.toOriginal k).thenMap f = family.map k) :
    f = family.glue levels :=
  Simplicial.Map.ext fun x => congrArg (fun g : Simplicial.Map (levels.stage (levels.levelOf x)) result =>
    g.apply ⟨x, levels.atLevel x⟩) (reads (levels.levelOf x))

end Family

variable (right : Simplicial.Map E T) (square : Square (levels.toOriginal 0) right)
  (stepLifts : ∀ n, Lifts (levels.step n) right)

private abbrev StageLift (n : Nat) := {localLift : Simplicial.Map (levels.stage n) E //
  localLift.thenMap right = (levels.toOriginal n).thenMap square.bottom}

private def partialLift : ∀ n, levels.StageLift right square n
  | 0 => ⟨square.top, square.commutes⟩
  | n+1 =>
    let earlier := partialLift n
    let lifted := stepLifts n ⟨earlier.val, (levels.toOriginal (n+1)).thenMap square.bottom, earlier.property⟩
    ⟨lifted.map, lifted.readsBottom⟩

private theorem partial_prev (n : Nat) :
    (levels.step n).thenMap (levels.partialLift right square stepLifts (n+1)).val =
      (levels.partialLift right square stepLifts n).val :=
  (stepLifts n _).readsTop

private def partialFamily : levels.Family E where
  map n := (levels.partialLift right square stepLifts n).val
  agrees {i j} le := by
    induction le with
    | refl => rfl
    | @step j le earlier =>
      change (levels.includeStage le).thenMap ((levels.step j).thenMap
        (levels.partialLift right square stepLifts (j+1)).val) = _
      exact (congrArg (levels.includeStage le).thenMap (levels.partial_prev right square stepLifts j)).trans earlier

/-- Successive exact lifts glue to an actual lift along the union. The
    construction keeps the given lift on the initial subpresheaf. -/
noncomputable def liftFromStages : Filler square where
  map := (levels.partialFamily right square stepLifts).glue levels
  readsTop := (levels.partialFamily right square stepLifts).glue_reads levels 0
  readsBottom := by
    apply Simplicial.Map.ext
    intro n x
    let level := levels.levelOf x
    let y : (levels.stage level).grade n := ⟨x, levels.atLevel x⟩
    exact congrArg (fun f : Simplicial.Map (levels.stage level) T => f.apply y)
      (levels.partialLift right square stepLifts level).property

end Filtration

end NatCubical.Glue.Sections.SignatureSimplicialFiltrationLifting
