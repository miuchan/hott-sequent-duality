import CubicalSignatureSimplicialRelativeFibreCylinder
import CubicalSignatureSimplicialStrictFibreNaturality

namespace NatCubical.Glue.Sections.SignatureSimplicialStrictFibreRectification

open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves.Nerve
  (OrdinalMap)
open SignatureSimplicialRealization (Simplicial)
open SignatureSimplicialFiltrationLifting (Filler Square)
open SignatureSimplicialNamedHomotopyFibre (completed fibre pathFactor projection boundary)
open SignatureSimplicialHornCompletion (factorizes left_injective left_lifts right_kan replaced)
open SignatureSimplicialKanHomotopyCategory (complete unit completeMap completeMap_reads)
open SignatureSimplicialStrictFibreNaturality (stationary)
open SignatureSimplicialFibreComparison (lifted liftedMotion movedFactor movedFactor_over)

universe u
noncomputable section

variable {X Y X' Y' : Simplicial.{u}} (f : Simplicial.Map X Y) (g : Simplicial.Map X' Y')

/-- A map of the actual factors, with its actual completed base map
    and strict readback on the original base. -/
structure FactorMap (t : Simplicial.Map Y Y') where
  base : Simplicial.Map (complete Y).val (complete Y').val
  total : Simplicial.Map (replaced (completed f)) (replaced (completed g))
  base_reads : (unit Y).thenMap base = t.thenMap (unit Y')
  over : total.thenMap (projection g) = (projection f).thenMap base

namespace FactorMap

variable {f g} {t : Simplicial.Map Y Y'} (factor : FactorMap f g t)

/-- Read the actual factor map at the supplied named fibre. -/
def onFibre (p : Simplicial.Map Simplicial.Point Y) (q : Simplicial.Map Simplicial.Point Y')
    (named : p.thenMap t = q) : Simplicial.Map (fibre f p) (fibre g q) where
  apply x := ⟨(factor.total.apply x.val.1, x.val.2), by
    have chart := congrArg (fun map => map.apply x.val.1) factor.over
    have old := congrArg factor.base.apply x.property
    have reads := congrArg (fun map => map.apply (p.apply x.val.2)) factor.base_reads
    exact chart.trans (old.trans (reads.trans
      (congrArg (fun map : Simplicial.Map Simplicial.Point Y' => (unit Y').apply (map.apply x.val.2)) named)))⟩
  natural a x := Subtype.ext (Prod.ext (factor.total.natural a x.val.1) rfl)

theorem onFibre_read {p : Simplicial.Map Simplicial.Point Y} {q : Simplicial.Map Simplicial.Point Y'}
    (named : p.thenMap t = q) {n : Nat} (x : (fibre f p).grade n) :
    ((factor.onFibre p q named).apply x).val.1 = factor.total.apply x.val.1 := rfl

end FactorMap

variable (s : Simplicial.Map X X') (t : Simplicial.Map Y Y') (commutes : s.thenMap g = f.thenMap t)

include commutes in
private theorem originalCap_over :
    (s.thenMap (pathFactor g)).thenMap (projection g) =
      (pathFactor f).thenMap ((projection f).thenMap (completeMap t)) := by
  have first := congrArg s.thenMap (factorizes (completed g))
  have middle := congrArg (· |> fun map => map.thenMap (unit Y')) commutes
  have last := congrArg (f.thenMap) (completeMap_reads t).symm
  have back := congrArg (· |> fun map => map.thenMap (completeMap t)) (factorizes (completed f)).symm
  exact first.trans (middle.trans (last.trans back))

private def selected : Filler
    (⟨s.thenMap (pathFactor g), (projection f).thenMap (completeMap t), originalCap_over f g s t commutes⟩ :
      Square (pathFactor f) (projection g)) :=
  left_lifts (completed f) (projection g) (right_kan (completed g))
    ⟨s.thenMap (pathFactor g), (projection f).thenMap (completeMap t), originalCap_over f g s t commutes⟩

/-- Rectify a strict square by requiring the exact original cap in its
    chosen total factor square. This uses an actual horn lift. -/
def strictCap : FactorMap f g t :=
  ⟨completeMap t, (selected f g s t commutes).map, completeMap_reads t, (selected f g s t commutes).readsBottom⟩

theorem strictCap_reads :
    (pathFactor f).thenMap (strictCap f g s t commutes).total = s.thenMap (pathFactor g) :=
  (selected f g s t commutes).readsTop

/-- The original chosen factor comparison for a stationary square. -/
def originalFactor : FactorMap f g t :=
  ⟨completeMap t, movedFactor f g s t (stationary f g s t commutes), completeMap_reads t,
    movedFactor_over f g s t (stationary f g s t commutes)⟩

theorem originalFactor_reads (p : Simplicial.Map Simplicial.Point Y) (q : Simplicial.Map Simplicial.Point Y')
    (named : p.thenMap t = q) :
    (originalFactor f g s t commutes).onFibre p q named =
      (named ▸ SignatureSimplicialFibreComparison.map f g s t (stationary f g s t commutes) p) := by
  cases named
  rfl

private abbrev strict := strictCap f g s t commutes
private abbrev actual := originalFactor f g s t commutes

private def baseMotion :
    Simplicial.Homotopy ((strict f g s t commutes).total.thenMap (projection g))
      ((actual f g s t commutes).total.thenMap (projection g)) where
  value x _ := ((projection f).thenMap (completeMap t)).apply x
  zero x := congrArg (fun map => map.apply x) (strict f g s t commutes).over.symm
  one x := congrArg (fun map => map.apply x) (actual f g s t commutes).over.symm
  natural a x _ := ((projection f).thenMap (completeMap t)).natural a x

private def capMotion :
    Simplicial.Homotopy ((pathFactor f).thenMap (strict f g s t commutes).total)
      ((pathFactor f).thenMap (actual f g s t commutes).total) where
  value x time := (lifted f g s t (stationary f g s t commutes)).line.apply (x, ⟨time⟩)
  zero x := ((liftedMotion f g s t (stationary f g s t commutes)).zero x).trans
    (congrArg (fun map => map.apply x) (strictCap_reads f g s t commutes).symm)
  one x := (liftedMotion f g s t (stationary f g s t commutes)).one x
  natural a x time := (liftedMotion f g s t (stationary f g s t commutes)).natural a x time

private theorem capMotion_over {n : Nat} (x : X.grade n) (time : OrdinalMap n 1) :
    (projection g).apply ((capMotion f g s t commutes).value x time) =
      (baseMotion f g s t commutes).value ((pathFactor f).apply x) time := by
  have read := congrArg (fun map => map.apply (x, ⟨time⟩)) (lifted f g s t (stationary f g s t commutes)).project
  change _ = (completeMap t).apply ((projection f).apply ((pathFactor f).apply x))
  change (projection g).apply ((capMotion f g s t commutes).value x time) =
    (unit Y').apply ((s.thenMap g).apply x) at read
  have h : (unit Y').apply ((s.thenMap g).apply x) = (unit Y').apply (t.apply (f.apply x)) :=
    congrArg (fun map => (unit Y').apply (map.apply x)) commutes
  have c : (unit Y').apply (t.apply (f.apply x)) = (completeMap t).apply ((unit Y).apply (f.apply x)) :=
    congrArg (fun map => map.apply (f.apply x)) (completeMap_reads t).symm
  have z : (completeMap t).apply ((unit Y).apply (f.apply x)) =
      (completeMap t).apply ((projection f).apply ((pathFactor f).apply x)) :=
    congrArg (fun map => (completeMap t).apply (map.apply x)) (factorizes (completed f)).symm
  exact read.trans (h.trans (c.trans z))

private def rectifiedMotion :=
  SignatureSimplicialRelativeFibreCylinder.extend (pathFactor f) (left_injective (completed f)) (projection g)
    (strict f g s t commutes).total (actual f g s t commutes).total
    (baseMotion f g s t commutes) (capMotion f g s t commutes) (capMotion_over f g s t commutes)
    (fun test mark => left_lifts (completed f) test (Classical.choice mark)) (right_kan (completed g))

variable (p : Simplicial.Map Simplicial.Point Y) (q : Simplicial.Map Simplicial.Point Y') (named : p.thenMap t = q)

/-- Rectifying a stationary comparison to the original strict cap
    does not change its fibre map up to homotopy. -/
def comparison :
    Simplicial.Homotopy ((strict f g s t commutes).onFibre p q named)
      ((actual f g s t commutes).onFibre p q named) where
  value x time := ⟨((rectifiedMotion f g s t commutes).motion.value x.val.1 time, x.val.2), by
    have over := (rectifiedMotion f g s t commutes).over x.val.1 time
    have old := congrArg (completeMap t).apply x.property
    have base := congrArg (fun map => map.apply (p.apply x.val.2)) (completeMap_reads t)
    exact over.trans (old.trans (base.trans
      (congrArg (fun map : Simplicial.Map Simplicial.Point Y' => (unit Y').apply (map.apply x.val.2)) named)))⟩
  zero x := Subtype.ext (Prod.ext ((rectifiedMotion f g s t commutes).motion.zero x.val.1) rfl)
  one x := Subtype.ext (Prod.ext ((rectifiedMotion f g s t commutes).motion.one x.val.1) rfl)
  natural a x time := Subtype.ext (Prod.ext ((rectifiedMotion f g s t commutes).motion.natural a x.val.1 time) rfl)

end
end NatCubical.Glue.Sections.SignatureSimplicialStrictFibreRectification
