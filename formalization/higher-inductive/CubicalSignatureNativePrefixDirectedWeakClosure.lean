import CubicalSignatureNativePrefixDirectedCellAcyclic

namespace NatCubical.Glue.Sections.SignatureNativePrefixRecursiveCellTower.Directed

open SignatureIdentityCompiler (Context)
open PrincipalMatching (DirectedStages)
open SignatureNativePrefixDirectedSlice (Chain Cocone)
open SignatureNativePrefixRecursiveCellAcyclic (WeakClass Laws)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CubicalMaps (Iso)

universe u

noncomputable section

variable {I : DirectedStages.{u}}

/-- The tail of a directed preorder above a fixed original stage. -/
def tail (I : DirectedStages.{u}) (a : I.Stage) : DirectedStages.{u} where
  Stage := {b : I.Stage // I.reaches a b}
  reaches b c := I.reaches b.val c.val
  start := ⟨a, I.refl a⟩
  refl b := I.refl b.val
  trans first next := I.trans first next
  upper b c := by
    obtain ⟨d, fromB, fromC⟩ := I.upper b.val c.val
    exact ⟨⟨d, I.trans b.property fromB⟩, fromB, fromC⟩

def onTail (chain : Chain.{u,u+1} I) (a : I.Stage) : Chain.{u,u+1} (tail I a) where
  stage b := chain.stage b.val
  advance step := chain.advance step
  identity point := chain.identity point
  compose first next point := chain.compose first next point

private def tailInclusion (chain : Chain.{u,u+1} I) (a : I.Stage) : Cocone (onTail chain a) chain.colimit where
  maps b := chain.inclusion b.val
  compatible step := chain.inclusion_advance step

private def common (a b : I.Stage) : I.Stage := Classical.choose (I.upper a b)

private theorem toCommon (a b : I.Stage) : I.reaches a (common a b) :=
  (Classical.choose_spec (I.upper a b)).1

private theorem otherToCommon (a b : I.Stage) : I.reaches b (common a b) :=
  (Classical.choose_spec (I.upper a b)).2

variable (chain : Chain.{u,u+1} I) (a : I.Stage)

private abbrev laterInTail (b : I.Stage) : (tail I a).Stage := ⟨common a b, toCommon a b⟩

private def intoTail (b : I.Stage) : Map (chain.stage b) (onTail chain a).colimit :=
  (chain.advance (otherToCommon a b)).thenMap ((onTail chain a).inclusion (laterInTail a b))

private theorem intoTail_reads {b : I.Stage} (c : (tail I a).Stage) (step : I.reaches b c.val) :
    intoTail chain a b = (chain.advance step).thenMap ((onTail chain a).inclusion c) := by
  obtain ⟨d, fromFirst, fromNext⟩ := (tail I a).upper (laterInTail a b) c
  have intoFirst := (onTail chain a).inclusion_advance fromFirst
  have intoNext := (onTail chain a).inclusion_advance fromNext
  exact (congrArg (chain.advance (otherToCommon a b)).thenMap intoFirst).symm.trans
    ((congrArg (fun map => map.thenMap ((onTail chain a).inclusion d))
      ((chain.advance_compose (otherToCommon a b) fromFirst).trans (chain.advance_compose step fromNext).symm)).trans
      (congrArg (chain.advance step).thenMap intoNext))

private def tailInverse : Cocone chain (onTail chain a).colimit where
  maps := intoTail chain a
  compatible {b c} step := by
    unfold intoTail
    have same := intoTail_reads chain a (laterInTail a c) (I.trans step (otherToCommon a c))
    exact (congrArg (fun map => map.thenMap ((onTail chain a).inclusion (laterInTail a c)))
      (chain.advance_compose step (otherToCommon a c))).trans same.symm

/-- Passing to a directed tail does not change the actual colimit. -/
def tailIso : Iso (onTail chain a).colimit chain.colimit where
  forward := (tailInclusion chain a).factor
  backward := (tailInverse chain a).factor
  backward_forward := by
    have same : (tailInclusion chain a).factor.thenMap (tailInverse chain a).factor = Map.identityMap _ :=
      (onTail chain a).ext fun b =>
        ((tailInverse chain a).factor_inclusion b.val).trans
          ((intoTail_reads chain a b (I.refl _)).trans
            (congrArg (fun map => map.thenMap ((onTail chain a).inclusion b)) (chain.advance_identity b.val)))
    intro _ value
    exact congrArg (fun map => map.apply value) same
  forward_backward := by
    have same : (tailInverse chain a).factor.thenMap (tailInclusion chain a).factor = Map.identityMap _ :=
      chain.ext fun b => chain.inclusion_advance (otherToCommon a b)
    intro _ value
    exact congrArg (fun map => map.apply value) same

private def constant (I : DirectedStages.{u}) (X : Context.{u}) : Chain.{u,u+1} I where
  stage _ := X
  advance _ := Map.identityMap X
  identity _ := rfl
  compose _ _ _ := rfl

private def constantCone (I : DirectedStages.{u}) (X : Context.{u}) : Cocone (constant I X) X where
  maps _ := Map.identityMap X
  compatible _ := rfl

private def constantIso (I : DirectedStages.{u}) (X : Context.{u}) : Iso X (constant I X).colimit where
  forward := (constant I X).inclusion I.start
  backward := (constantCone I X).factor
  backward_forward _ := rfl
  forward_backward := by
    have same : (constantCone I X).factor.thenMap ((constant I X).inclusion I.start) = Map.identityMap _ :=
      (constant I X).ext fun a => by
        obtain ⟨b, fromStart, fromA⟩ := I.upper I.start a
        exact ((constant I X).inclusion_advance fromStart).symm.trans
          ((constant I X).inclusion_advance fromA)
    intro _ value
    exact congrArg (fun map => map.apply value) same

/-- A directed family of maps between the original pointwise diagrams. -/
structure Maps (source target : Chain.{u,u+1} I) where
  atStage : ∀ a, Map (source.stage a) (target.stage a)
  commutes : ∀ {a b} (step : I.reaches a b),
    (source.advance step).thenMap (atStage b) = (atStage a).thenMap (target.advance step)

def Maps.colimit {source target : Chain.{u,u+1} I} (maps : Maps source target) : Map source.colimit target.colimit :=
  (Cocone.mk (fun a => (maps.atStage a).thenMap (target.inclusion a)) (fun {_ b} step =>
    (congrArg (fun map => map.thenMap (target.inclusion b)) (maps.commutes step)).trans
      (congrArg (maps.atStage _).thenMap (target.inclusion_advance step)))).factor

def ClosedUnderDirectedColimits (weak : WeakClass.{u}) : Prop :=
  ∀ {I : DirectedStages.{u}} {source target : Chain.{u,u+1} I} (maps : Maps source target),
    (∀ a, weak (maps.atStage a)) → weak maps.colimit

private def fromStage : Maps (constant (tail I a) (chain.stage a)) (onTail chain a) where
  atStage b := chain.advance b.property
  commutes {b _c} step := (chain.advance_compose b.property step).symm

/-- The original leg is the colimit of the stage maps from one fixed
    carrier to its tail, with comparison by the two actual colimit isos. -/
theorem colimitLeg_weak_of_closed {weak : WeakClass.{u}}
    (compose : ∀ {X Y Z : Context.{u}} (f : Map X Y) (g : Map Y Z), weak f → weak g → weak (f.thenMap g))
    (isoWeak : ∀ {X Y : Context.{u}} (iso : Iso X Y), weak iso.forward)
    (closed : ClosedUnderDirectedColimits weak)
    (tested : ∀ {a b} (step : I.reaches a b), weak (chain.advance step)) : weak (chain.inclusion a) := by
  let first := constantIso (tail I a) (chain.stage a)
  let last := tailIso chain a
  let comparison := (fromStage chain a).colimit
  have literal : (first.forward.thenMap comparison).thenMap last.forward = chain.inclusion a :=
    chain.inclusion_advance (I.refl a)
  exact literal ▸ compose _ last.forward
    (compose first.forward comparison (isoWeak first) (closed (fromStage chain a) fun _ => tested _)) (isoWeak last)

/-- Filtered-arrow closure in the ambient weak class supplies the
    directed law used by guarded recursive attachments. -/
theorem WeakLaws.ofColimitClosure {weak : WeakClass.{u}} (step : Laws weak)
    (identity : ∀ X : Context.{u}, weak (Map.identityMap X))
    (compose : ∀ {X Y Z : Context.{u}} (f : Map X Y) (g : Map Y Z), weak f → weak g → weak (f.thenMap g))
    (isoWeak : ∀ {X Y : Context.{u}} (iso : Iso X Y), weak iso.forward)
    (closed : ClosedUnderDirectedColimits weak) : WeakLaws weak :=
  ⟨step, identity, compose, fun chain _ tested a => colimitLeg_weak_of_closed chain a compose isoWeak closed tested⟩

end
end NatCubical.Glue.Sections.SignatureNativePrefixRecursiveCellTower.Directed
