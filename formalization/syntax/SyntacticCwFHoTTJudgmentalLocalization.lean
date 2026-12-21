import SyntacticCwFHoTTJudgmentalPathLimits

namespace SyntacticCwF.HoTTComprehension.Judgmental

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Functor Inverse)

universe u v

variable {X Y Z : TelescopeContext}

/-- Weak equivalences of the written HoTT context category modulo
    typed conversion are the maps with a whole-context homotopy inverse. -/
noncomputable abbrev Weak (f : Arrow X Y) : Prop := actualContextualPathObjects.Weak f

noncomputable abbrev homotopyCategory : SortCategory := actualContextualPathObjects.quotient

noncomputable def homotopyQuotient : Functor category homotopyCategory := actualContextualPathObjects.include_

theorem weak_iff_iso (f : Arrow X Y) :
    Weak f ↔ Nonempty (Inverse (E := homotopyCategory) (homotopyQuotient.map f)) :=
  actualContextualPathObjects.weak_iff_iso f

/-- A map with the checked displayed lifting property admits a strict
    section on one side and a whole-context path on the other. -/
theorem weak_of_lifts (i : Arrow X Y) (lifting : LiftsWrittenDisplays i) : Weak i := by
  let tower := declarations X.written X.formed
  let terminal := classOf (forgetAll Y)
  have agrees : comp i terminal = comp (category.id X) (classOf tower.projection) :=
    (forget_unique _).trans (forget_unique _).symm
  obtain ⟨retract, retracts, _⟩ := lifting.telescope tower (category.id X) terminal agrees
  let path := contextualPath Y
  obtain ⟨named, first, next⟩ := path.reflexive i
  have reflRead : comp i (comp retract i) = i :=
    (category.assoc _ _ _).symm.trans ((congrArg (fun arrow => comp arrow i) retracts).trans (category.id_then i))
  obtain ⟨whole, _, start, finish⟩ := extendContextPath actualEndpointLimit i lifting (comp retract i) (category.id Y)
    named (first.trans reflRead.symm) (next.trans (category.then_id i).symm)
  exact ⟨retract, retracts ▸ (contextualPath X).reflexive (category.id X), ⟨whole, start, finish⟩⟩

/-- Composition of the actual inverse maps in their reverse order. -/
def compositeInverse {D : SortCategory.{u,v}} {A B C : D.Obj} {first : D.Hom A B} {next : D.Hom B C}
    (i : Inverse first) (j : Inverse next) : Inverse (D.thenDo first next) where
  inv := D.thenDo j.inv i.inv
  forward_inv := by
    calc
      _ = D.thenDo first (D.thenDo next (D.thenDo j.inv i.inv)) := D.assoc _ _ _
      _ = D.thenDo first (D.thenDo (D.thenDo next j.inv) i.inv) := congrArg (D.thenDo first) (D.assoc _ _ _).symm
      _ = D.thenDo first (D.thenDo (D.id _) i.inv) := congrArg (fun f => D.thenDo first (D.thenDo f i.inv)) j.forward_inv
      _ = D.thenDo first i.inv := congrArg (D.thenDo first) (D.id_then i.inv)
      _ = _ := i.forward_inv
  inv_forward := by
    calc
      _ = D.thenDo j.inv (D.thenDo i.inv (D.thenDo first next)) := D.assoc _ _ _
      _ = D.thenDo j.inv (D.thenDo (D.thenDo i.inv first) next) := congrArg (D.thenDo j.inv) (D.assoc _ _ _).symm
      _ = D.thenDo j.inv (D.thenDo (D.id _) next) := congrArg (fun f => D.thenDo j.inv (D.thenDo f next)) i.inv_forward
      _ = D.thenDo j.inv next := congrArg (D.thenDo j.inv) (D.id_then next)
      _ = _ := j.inv_forward

theorem weak_two_of_three (first : Arrow X Y) (next : Arrow Y Z) :
    (Weak first → Weak next → Weak (comp first next)) ∧
      (Weak first → Weak (comp first next) → Weak next) ∧ (Weak next → Weak (comp first next) → Weak first) := by
  let D := homotopyCategory
  let F := homotopyQuotient
  have mapped : F.map (comp first next) = D.thenDo (F.map first) (F.map next) := F.map_comp first next
  refine ⟨fun left right => ?_, fun left total => ?_, fun right total => ?_⟩
  · obtain ⟨i⟩ := (weak_iff_iso first).mp left
    obtain ⟨j⟩ := (weak_iff_iso next).mp right
    exact (weak_iff_iso (comp first next)).mpr ⟨mapped.symm ▸ compositeInverse i j⟩
  · obtain ⟨i⟩ := (weak_iff_iso first).mp left
    obtain ⟨both⟩ := (weak_iff_iso (comp first next)).mp total
    let inverseI : Inverse (E := D) i.inv := ⟨F.map first, i.inv_forward, i.forward_inv⟩
    have read : D.thenDo i.inv (F.map (comp first next)) = F.map next :=
      (congrArg (D.thenDo i.inv) mapped).trans ((D.assoc _ _ _).symm.trans
        ((congrArg (fun f => D.thenDo f (F.map next)) i.inv_forward).trans (D.id_then _)))
    exact (weak_iff_iso next).mpr ⟨read ▸ compositeInverse inverseI both⟩
  · obtain ⟨j⟩ := (weak_iff_iso next).mp right
    obtain ⟨both⟩ := (weak_iff_iso (comp first next)).mp total
    let inverseJ : Inverse (E := D) j.inv := ⟨F.map next, j.inv_forward, j.forward_inv⟩
    have read : D.thenDo (F.map (comp first next)) j.inv = F.map first :=
      (congrArg (fun f => D.thenDo f j.inv) mapped).trans ((D.assoc _ _ _).trans
        ((congrArg (D.thenDo (F.map first)) j.forward_inv).trans (D.then_id _)))
    exact (weak_iff_iso first).mpr ⟨read ▸ compositeInverse both inverseJ⟩

/-- Saturation in the actual homotopy category gives two-out-of-six. -/
theorem weak_two_of_six {W : TelescopeContext} (first : Arrow X Y) (middle : Arrow Y Z) (last : Arrow Z W)
    (front : Weak (comp first middle)) (back : Weak (comp middle last)) :
    Weak first ∧ Weak middle ∧ Weak last ∧ Weak (comp (comp first middle) last) := by
  let D := homotopyCategory
  let F := homotopyQuotient
  let f := F.map first
  let g := F.map middle
  let h := F.map last
  obtain ⟨left⟩ := (weak_iff_iso (comp first middle)).mp front
  obtain ⟨right⟩ := (weak_iff_iso (comp middle last)).mp back
  have leftRead : D.thenDo (D.thenDo left.inv f) g = D.id Z :=
    (D.assoc left.inv f g).trans ((congrArg (D.thenDo left.inv) (F.map_comp first middle).symm).trans left.inv_forward)
  have rightRead : D.thenDo g (D.thenDo h right.inv) = D.id Y :=
    (D.assoc g h right.inv).symm.trans
      ((congrArg (fun arrow => D.thenDo arrow right.inv) (F.map_comp middle last).symm).trans right.forward_inv)
  have agrees : D.thenDo left.inv f = D.thenDo h right.inv := by
    let before := D.thenDo left.inv f
    let after := D.thenDo h right.inv
    exact (D.then_id before).symm.trans
      ((congrArg (D.thenDo before) rightRead.symm).trans
        ((D.assoc before g after).symm.trans
          ((congrArg (fun arrow => D.thenDo arrow after) leftRead).trans (D.id_then after))))
  have weakMiddle := (weak_iff_iso middle).mpr ⟨⟨D.thenDo h right.inv, rightRead,
    (congrArg (fun arrow => D.thenDo arrow g) agrees).symm.trans leftRead⟩⟩
  have weakFirst := (weak_two_of_three first middle).2.2 weakMiddle front
  have weakLast := (weak_two_of_three middle last).2.1 weakMiddle back
  exact ⟨weakFirst, weakMiddle, weakLast, (weak_two_of_three (comp first middle) last).1 front weakLast⟩

/-- The ordinary localization universal property holds for the actual
    typed syntactic category and its constructed whole-context paths. -/
theorem localization {D : SortCategory.{u,v}} (F : Functor category D)
    (inverts : ∀ {X Y : TelescopeContext} (f : Arrow X Y), Weak f → Nonempty (Inverse (F.map f))) :
    ∃ induced : Functor homotopyCategory D, homotopyQuotient.comp induced = F ∧
      ∀ other : Functor homotopyCategory D, homotopyQuotient.comp other = F → other = induced :=
  actualContextualPathObjects.localization F inverts

end SyntacticCwF.HoTTComprehension.Judgmental
