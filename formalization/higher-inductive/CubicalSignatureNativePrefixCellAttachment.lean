import CubicalSignatureNativePrefixRelativeMapSpaces

namespace NatCubical.Glue.Sections.SignatureNativePrefixCellAttachment

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)

universe u

noncomputable section

variable {K D S : Context.{u}} (includeGuard : Map K D) (boundary : Map K S)

/-- Identify just the original two images of each actual guard cube. -/
inductive Identify {d : Nat} : S.At d ⊕ D.At d → S.At d ⊕ D.At d → Prop where
  | guard (point : K.At d) : Identify (.inl (boundary.apply point)) (.inr (includeGuard.apply point))

private def rawRestrict {d e : Nat} (point : S.At d ⊕ D.At d) (sub : CubeSub d e) : S.At e ⊕ D.At e :=
  match point with
  | .inl value => .inl (S.restrict value sub)
  | .inr value => .inr (D.restrict value sub)

private def reduce {d e : Nat} (point : Quot (Identify includeGuard boundary (d := d))) (sub : CubeSub d e) :
    Quot (Identify includeGuard boundary (d := e)) :=
  Quot.lift (fun point => Quot.mk _ (rawRestrict point sub)) (fun _ _ same => by
    cases same with
    | guard point =>
      change Quot.mk _ (Sum.inl (S.restrict (boundary.apply point) sub)) =
        Quot.mk _ (Sum.inr (D.restrict (includeGuard.apply point) sub))
      rw [boundary.natural, includeGuard.natural]
      exact Quot.sound (Identify.guard _)) point

/-- A literal cubical pushout. All cubical substitutions are inherited
    from the original seed and cell and respect the attached guard. -/
def pushout : Context.{u} where
  At d := Quot (Identify includeGuard boundary (d := d))
  restrict := reduce includeGuard boundary
  identity point := by
    induction point using Quot.ind with
    | mk side =>
      cases side with
      | inl point => exact congrArg (fun value => Quot.mk _ (Sum.inl value)) (S.identity point)
      | inr point => exact congrArg (fun value => Quot.mk _ (Sum.inr value)) (D.identity point)
  compose point first next := by
    induction point using Quot.ind with
    | mk side =>
      cases side with
      | inl point => exact congrArg (fun value => Quot.mk _ (Sum.inl value)) (S.compose point first next)
      | inr point => exact congrArg (fun value => Quot.mk _ (Sum.inr value)) (D.compose point first next)
  congruent := fun {_ _} point {_ _} same => by
    induction point using Quot.ind with
    | mk side =>
      cases side with
      | inl point => exact congrArg (fun value => Quot.mk _ (Sum.inl value)) (S.congruent point same)
      | inr point => exact congrArg (fun value => Quot.mk _ (Sum.inr value)) (D.congruent point same)

def seed : Map S (pushout includeGuard boundary) := ⟨fun point => Quot.mk _ (.inl point), fun _ _ => rfl⟩

def cell : Map D (pushout includeGuard boundary) := ⟨fun point => Quot.mk _ (.inr point), fun _ _ => rfl⟩

theorem glue : boundary.thenMap (seed includeGuard boundary) = includeGuard.thenMap (cell includeGuard boundary) :=
  Map.equal_of_apply_eq fun point => Quot.sound (Identify.guard point)

section Monic

variable (mono : ∀ d, Function.Injective (@includeGuard.apply d))

private def attachedSeed {d : Nat} (point : D.At d) : Option (S.At d) := by
  classical
  exact if inside : ∃ guard : K.At d, includeGuard.apply guard = point then
    some (boundary.apply (Classical.choose inside)) else none

include mono in
private theorem attachedSeed_guard {d : Nat} (point : K.At d) :
    attachedSeed includeGuard boundary (includeGuard.apply point) = some (boundary.apply point) := by
  classical
  have found : ∃ guard : K.At d, includeGuard.apply guard = includeGuard.apply point := ⟨point, rfl⟩
  unfold attachedSeed
  rw [dite_eq_left found]
  exact congrArg (fun guard => some (boundary.apply guard)) (mono d (Classical.choose_spec found))

private def observeSeed {d : Nat} (point : (pushout includeGuard boundary).At d) : Option (S.At d) :=
  Quot.lift (fun site : S.At d ⊕ D.At d => site.elim some (attachedSeed includeGuard boundary))
    (fun (first next : S.At d ⊕ D.At d) (same : Identify includeGuard boundary first next) => by
      cases same with
      | guard point => exact (attachedSeed_guard includeGuard boundary mono point).symm) point

include mono

/-- A monic original guard does not identify any two seed cubes. -/
theorem seed_mono (d : Nat) : Function.Injective (@(seed includeGuard boundary).apply d) := by
  intro first next identified
  exact Option.some.inj (congrArg (observeSeed includeGuard boundary mono) identified)

/-- The old seed and cell reads agree at a probe precisely when it is
    an actual retained guard identification. -/
theorem seed_cell_iff {d : Nat} (old : S.At d) (added : D.At d) :
    (seed includeGuard boundary).apply old = (cell includeGuard boundary).apply added ↔
      ∃ guard : K.At d, includeGuard.apply guard = added ∧ boundary.apply guard = old := by
  constructor
  · intro same
    have observed := congrArg (observeSeed includeGuard boundary mono) same
    change some old = attachedSeed includeGuard boundary added at observed
    unfold attachedSeed at observed
    split at observed
    · rename_i found
      exact ⟨Classical.choose found, Classical.choose_spec found, (Option.some.inj observed).symm⟩
    · cases observed
  · rintro ⟨guard, rfl, rfl⟩
    exact Quot.sound (Identify.guard guard)

end Monic

section Universal

variable {E : Context.{u}} (onSeed : Map S E) (onCell : Map D E)
  (agrees : boundary.thenMap onSeed = includeGuard.thenMap onCell)

/-- The literal universal map, determined on the two original sources. -/
def descend : Map (pushout includeGuard boundary) E where
  apply {d} point := Quot.lift (fun site : S.At d ⊕ D.At d => site.elim onSeed.apply onCell.apply)
    (fun (first next : S.At d ⊕ D.At d) (same : Identify includeGuard boundary first next) => by
      cases same with
      | guard point => exact congrArg (fun move => move.apply point) agrees) point
  natural point sub := by
    induction point using Quot.ind with
    | mk site =>
      cases site with
      | inl site => exact onSeed.natural site sub
      | inr site => exact onCell.natural site sub

theorem descend_seed : (seed includeGuard boundary).thenMap (descend includeGuard boundary onSeed onCell agrees) = onSeed := rfl

theorem descend_cell : (cell includeGuard boundary).thenMap (descend includeGuard boundary onSeed onCell agrees) = onCell := rfl

theorem ext {first next : Map (pushout includeGuard boundary) E}
    (seed_eq : (seed includeGuard boundary).thenMap first = (seed includeGuard boundary).thenMap next)
    (cell_eq : (cell includeGuard boundary).thenMap first = (cell includeGuard boundary).thenMap next) : first = next := by
  apply Map.equal_of_apply_eq
  intro d point
  induction point using Quot.ind with
  | mk site =>
    cases site with
    | inl site => exact congrArg (fun move => move.apply site) seed_eq
    | inr site => exact congrArg (fun move => move.apply site) cell_eq

theorem descend_unique (candidate : Map (pushout includeGuard boundary) E)
    (old : (seed includeGuard boundary).thenMap candidate = onSeed)
    (new : (cell includeGuard boundary).thenMap candidate = onCell) :
    candidate = descend includeGuard boundary onSeed onCell agrees :=
  ext includeGuard boundary old new

end Universal

section Slice

variable {A E : Context.{u}} (overS : Map S A) (overD : Map D A)
  (fits : boundary.thenMap overS = includeGuard.thenMap overD) (target : Map E A)

abbrev over := descend includeGuard boundary overS overD fits

/-- Two maps in the strict slice preserving the original attaching map. -/
structure Cocone where
  onSeed : Map S E
  onCell : Map D E
  seedOver : onSeed.thenMap target = overS
  cellOver : onCell.thenMap target = overD
  agrees : boundary.thenMap onSeed = includeGuard.thenMap onCell

namespace Cocone

variable {overS overD target}

theorem ext {first next : Cocone includeGuard boundary overS overD target}
    (old : first.onSeed = next.onSeed) (new : first.onCell = next.onCell) : first = next := by
  cases first
  cases next
  cases old
  cases new
  rfl

def read (map : FamilyMap (over includeGuard boundary overS overD fits) target (Map.identityMap A)) :
    Cocone includeGuard boundary overS overD target where
  onSeed := (seed includeGuard boundary).thenMap map.value
  onCell := (cell includeGuard boundary).thenMap map.value
  seedOver := Map.equal_of_apply_eq fun point => map.over ((seed includeGuard boundary).apply point)
  cellOver := Map.equal_of_apply_eq fun point => map.over ((cell includeGuard boundary).apply point)
  agrees := congrArg (fun move => move.thenMap map.value) (glue includeGuard boundary)

variable (data : Cocone includeGuard boundary overS overD target)

def name : FamilyMap (over includeGuard boundary overS overD fits) target (Map.identityMap A) where
  value := descend includeGuard boundary data.onSeed data.onCell data.agrees
  over point := by
    have projected : (descend includeGuard boundary data.onSeed data.onCell data.agrees).thenMap target =
        over includeGuard boundary overS overD fits :=
      SignatureNativePrefixCellAttachment.ext includeGuard boundary data.seedOver data.cellOver
    exact congrArg (fun move => move.apply point) projected

theorem read_name : read includeGuard boundary fits (name includeGuard boundary fits data) = data :=
  Cocone.ext includeGuard boundary (first := read includeGuard boundary fits (name includeGuard boundary fits data))
    (next := data) rfl rfl

theorem name_read (map : FamilyMap (over includeGuard boundary overS overD fits) target (Map.identityMap A)) :
    name includeGuard boundary fits (read includeGuard boundary fits map) = map := by
  have same : (name includeGuard boundary fits (read includeGuard boundary fits map)).value = map.value :=
    SignatureNativePrefixCellAttachment.ext includeGuard boundary rfl rfl
  exact FamilyMap.equal_of_value_eq fun point => congrArg (fun move => move.apply point) same

end Cocone

end Slice

end
end NatCubical.Glue.Sections.SignatureNativePrefixCellAttachment
