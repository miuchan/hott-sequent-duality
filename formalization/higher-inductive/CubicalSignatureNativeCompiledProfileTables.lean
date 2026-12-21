import CubicalSignatureNativeCompiledFiniteTableTower

namespace NatCubical.Glue.Sections.SignatureNativeCompiledProfileTables

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeDependentSorts (Model)
open SignatureNativeCompiledTableTower (Index entry motions)
open SignatureNativeCompiledFiniteTableTower (Discrete)
open SignatureNativeCompiledAttachmentTower (FirstStageChart)
open SignatureNativePrefixGuardedEndpoints (Rule)
open SignatureNativeGuardedCellFilling (faceContext pullFace inclusion)
open SignatureNativePrefixRecursiveCellTower (Object Move Endofunctor)
open SignatureNativePrefixRecursiveCellTower.Directed (Diagram)
open SignatureNativePrefixGuardedRawTableRule (rawSignature)
open SignatureNativePrefixRelativeMapSpaces (Product snd tensor)
open SignatureNativeArityMotionTables (Tables mapTables_evaluate)
open PrincipalMatching (DirectedStages OrdinalShape)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CubicalMaps (Iso)
open DependentProduct (Section evaluate evaluate_natural evaluate_eq)

universe u

noncomputable section

variable {P : Type u} (J : P → Type u)

/-- The cubical parameter may move. The discrete profile selecting
    the actual dependent slot type is fixed by every restriction. -/
abbrev Profiles (P : Type u) (C : Context.{u}) := Product (Discrete P) C

abbrev Slots (C : Context.{u}) := Product (Discrete (Sigma J)) C

variable {C : Context.{u}}

def q : Map (Slots J C) (Profiles P C) :=
  tensor ⟨fun slot => ⟨slot.down.1⟩, fun _ _ => rfl⟩ (Map.identityMap C)

private abbrev branch {d : Nat} (name : (Profiles P C).At d) : P := name.1.down

/-- The literal values at the original complete external profile. -/
def Coordinates (C X : Context.{u}) : Context.{u} where
  At d := (name : (Profiles P C).At d) × (J (branch name) → X.At d)
  restrict entry sub := ⟨(Profiles P C).restrict entry.1 sub, fun slot => X.restrict (entry.2 slot) sub⟩
  identity value := Sigma.ext ((Profiles P C).identity value.1) (heq_of_eq (funext fun _ => X.identity _))
  compose value first next := Sigma.ext ((Profiles P C).compose value.1 first next)
    (heq_of_eq (funext fun _ => X.compose _ _ _))
  congruent value _ _ same := Sigma.ext ((Profiles P C).congruent value.1 same)
    (heq_of_eq (funext fun _ => X.congruent _ same))

def coordinate (X : Context.{u}) : Map (Coordinates J C X) (Profiles P C) :=
  ⟨Sigma.fst, fun _ _ => rfl⟩

def mapValues {X Y : Context.{u}} (move : Map X Y) : Map (Coordinates J C X) (Coordinates J C Y) :=
  ⟨fun value => ⟨value.1, fun slot => move.apply (value.2 slot)⟩,
    fun value sub => Sigma.ext rfl (heq_of_eq (funext fun slot => move.natural (value.2 slot) sub))⟩

private def topSlot {d : Nat} (name : (Profiles P C).At d) (slot : J (branch name)) : (Slots J C).At d :=
  (⟨⟨name.1.down, slot⟩⟩, name.2)

private def chosenIndex {d e : Nat} {name : (Profiles P C).At d} {sub : CubeSub d e} {slot : (Slots J C).At e}
    (named : (q J).apply slot = (Profiles P C).restrict name sub) : J (branch name) :=
  (congrArg branch named) ▸ slot.1.down.2

private theorem topSlot_restrict {d e : Nat} (name : (Profiles P C).At d) (sub : CubeSub d e)
    (slot : (Slots J C).At e) (named : (q J).apply slot = (Profiles P C).restrict name sub) :
    (Slots J C).restrict (topSlot J name (chosenIndex J named)) sub = slot := by
  rcases name with ⟨⟨profile⟩, time⟩
  rcases slot with ⟨⟨⟨other, chosen⟩⟩, otherTime⟩
  have same : other = profile := congrArg branch named
  subst other
  exact Prod.ext rfl (congrArg Prod.snd named).symm

variable (face : CofibrantParameterFace Cofibrations.original (Profiles P C))
  (select : Map (faceContext face) (Slots J C)) (selects : select.thenMap (q J) = inclusion face)

/-- A selected slot for every profile yields an actual section on any
    original written face, without changing its clock. -/
def selection (choose : ∀ profile, J profile) : Map (faceContext face) (Slots J C) :=
  ⟨fun point => topSlot J point.val (choose (branch point.val)), fun _ _ => rfl⟩

abbrev theory := rawSignature (A := Index) (q J) face select selects

variable (X : Object Index.{u})

private abbrev Arity := ((theory J face select selects).input.obj X).total
private abbrev Guard := ((theory J face select selects).guard.obj X).total
private abbrev Entries := Tables (q J) (snd X.total (Slots J C))
abbrev GuardCoordinates := faceContext (pullFace face (coordinate (C := C) J X.total))

private def top {d : Nat} (table : (Entries (C := C) J X).At d) (slot : J (branch table.1)) : X.total.At d :=
  (evaluate table (topSlot J table.1 slot) rfl).1

private theorem top_natural {d e : Nat} (table : (Entries (C := C) J X).At d) (slot : J (branch table.1))
    (sub : CubeSub d e) :
    X.total.restrict (top J X table slot) sub = top J X ((Entries (C := C) J X).restrict table sub) slot :=
  congrArg Prod.fst (evaluate_natural table (topSlot J table.1 slot) rfl sub rfl)

private def pack : Map (Arity J face select selects X) (Coordinates J C X.total) where
  apply point := ⟨point.val.2.1, top J X point.val.2⟩
  natural point sub := Sigma.ext rfl (heq_of_eq (funext fun slot => top_natural J X point.val.2 slot sub))

private def tableOf {d : Nat} (name : (Profiles P C).At d) (values : J (branch name) → X.total.At d) :
    (Entries (C := C) J X).At d :=
  ⟨name, {
    apply sub slot named := (X.total.restrict (values (chosenIndex J named)) sub, slot)
    atArgument _ _ _ := rfl
    natural sub _ named next _ := Prod.ext (X.total.compose (values (chosenIndex J named)) sub next) rfl
    congruent same _ named _ := Prod.ext (X.total.congruent (values (chosenIndex J named)) same) rfl }⟩

private theorem tableOf_restrict {d e : Nat} (point : (Coordinates J C X.total).At d) (sub : CubeSub d e) :
    (Entries (C := C) J X).restrict (tableOf J X point.1 point.2) sub =
      tableOf J X ((Coordinates J C X.total).restrict point sub).1
        ((Coordinates J C X.total).restrict point sub).2 := by
  refine Sigma.ext rfl (heq_of_eq (Section.ext ?_))
  intro f probe slot named
  let atOld := named.trans ((Profiles P C).compose point.1 sub probe)
  exact Prod.ext (X.total.compose (point.2 (chosenIndex J atOld)) sub probe).symm rfl

private theorem one_point {d : Nat} (first next : Index.{u}.At d) : first = next := by
  cases first
  cases next
  rfl

private def unpack : Map (Coordinates J C X.total) (Arity J face select selects X) where
  apply point := ⟨((PUnit.unit, point.1), tableOf J X point.1 point.2),
    Sigma.ext rfl (heq_of_eq (Section.ext fun _ _ _ => Prod.ext (one_point _ _) rfl))⟩
  natural point sub := Subtype.ext (Prod.ext rfl (tableOf_restrict J X point sub))

private theorem unpack_pack {d : Nat} (point : (Arity J face select selects X).At d) :
    (unpack J face select selects X).apply ((pack J face select selects X).apply point) = point := by
  have time : point.val.2.1 = point.val.1.2 := congrArg Sigma.fst point.property
  apply Subtype.ext
  refine Prod.ext (Prod.ext (one_point _ _) time) (Sigma.ext rfl (heq_of_eq (Section.ext ?_)))
  intro e probe slot named
  let table := point.val.2
  let atTop := topSlot J table.1 (chosenIndex J named)
  have atIdentity : (q J).apply atTop = (Profiles P C).restrict table.1 CubeSub.identity :=
    ((Profiles P C).identity table.1).symm
  have atProbe : (q J).apply ((Slots J C).restrict atTop probe) =
      (Profiles P C).restrict table.1 (CubeSub.identity.thenDo probe) := rfl
  have step := table.2.natural CubeSub.identity atTop atIdentity probe atProbe
  have sameSub : CubeEquivalent (CubeSub.identity.thenDo probe) probe := fun axis valuation =>
    congrArg (fun (sub : CubeSub d e) => (sub axis).erase.eval valuation) (cube_left_identity probe)
  have moved := step.trans ((table.2.congruent sameSub ((Slots J C).restrict atTop probe) atProbe
    ((congrArg (q J).apply (topSlot_restrict J table.1 probe slot named)).trans named)).trans
      (table.2.apply_arg_eq probe (topSlot_restrict J table.1 probe slot named)
        ((congrArg (q J).apply (topSlot_restrict J table.1 probe slot named)).trans named) named))
  refine Prod.ext ?_ (table.2.atArgument probe slot named).symm
  change X.total.restrict (top J X table (chosenIndex J named)) probe = (table.2.apply probe slot named).1
  exact congrArg (fun value : (Product X.total (Slots J C)).At e => value.1) moved

private theorem pack_unpack {d : Nat} (point : (Coordinates J C X.total).At d) :
    (pack J face select selects X).apply ((unpack J face select selects X).apply point) = point :=
  Sigma.ext rfl (heq_of_eq (funext fun slot => X.total.identity (point.2 slot)))

/-- Reading the top slot values gives an exact isomorphism for the
    actual raw table, including generalized substitutions of any rank. -/
def arityIso : Iso (Arity J face select selects X) (Coordinates J C X.total) :=
  ⟨pack J face select selects X, unpack J face select selects X,
    unpack_pack J face select selects X, pack_unpack J face select selects X⟩

def guardIso : Iso (Guard J face select selects X) (GuardCoordinates J face X) where
  forward := ⟨fun point => ⟨(pack J face select selects X).apply point.val, by
      have clock : point.val.val.2.1 = point.val.val.1.2 := congrArg Sigma.fst point.val.property
      change face.Holds point.val.val.2.1
      exact clock.symm ▸ (show face.Holds point.val.val.1.2 from point.property)⟩,
    fun point sub => Subtype.ext ((pack J face select selects X).natural point.val sub)⟩
  backward := ⟨fun point => ⟨(unpack J face select selects X).apply point.val, point.property⟩,
    fun point sub => Subtype.ext ((unpack J face select selects X).natural point.val sub)⟩
  backward_forward point := Subtype.ext (unpack_pack J face select selects X point.val)
  forward_backward point := Subtype.ext (pack_unpack J face select selects X point.val)

variable {X} {Y : Object Index.{u}} (move : Move X Y)

theorem arityIso_change : ((theory J face select selects).input.map move).val.thenMap (arityIso J face select selects Y).forward =
    (arityIso J face select selects X).forward.thenMap (mapValues J move.val) := by
  apply Map.equal_of_apply_eq
  intro d point
  refine Sigma.ext rfl (heq_of_eq (funext fun slot => ?_))
  exact congrArg (fun value : (Product Y.total (Slots J C)).At d => value.1)
    (mapTables_evaluate (a := snd X.total (Slots J C)) (b := snd Y.total (Slots J C))
      (q J) (tensor move.val (Map.identityMap (Slots J C))) rfl
      point.val.2 (topSlot J point.val.2.1 slot) rfl)

theorem guardIso_change {d : Nat} (point : (Guard J face select selects X).At d) :
    ((guardIso J face select selects Y).forward.apply (((theory J face select selects).guard.map move).val.apply point)).val =
      (mapValues J move.val).apply ((guardIso J face select selects X).forward.apply point).val :=
  congrArg (fun map => map.apply point.val) (arityIso_change J face select selects move)

section Coordinates

variable {X Y : Context.{u}} {d : Nat}

private theorem values_eq {first next : (Coordinates J C X).At d} (same : first = next)
    (slot : J (branch first.1)) :
    first.2 slot = next.2 ((congrArg branch (congrArg Sigma.fst same)) ▸ slot) := by
  cases same
  rfl

private theorem coordinate_ext {first next : (Coordinates J C X).At d}
    (same : first.1 = next.1)
    (values : ∀ slot, first.2 slot = next.2 ((congrArg branch same) ▸ slot)) : first = next := by
  rcases first with ⟨name, values⟩
  rcases next with ⟨nextName, nextValues⟩
  cases same
  exact Sigma.ext rfl (heq_of_eq (funext values))

end Coordinates

section Boundary

variable (X : Object Index.{u})

def selectedIndex {d : Nat} (point : (GuardCoordinates J face X).At d) : J (branch point.val.1) :=
  chosenIndex J (sub := CubeSub.identity)
    ((congrArg (fun map => map.apply (⟨point.val.1, point.property⟩ : (faceContext face).At d)) selects).trans
      ((Profiles P C).identity point.val.1).symm)

theorem guard_inclusion {d : Nat} (point : (Guard J face select selects X).At d) :
    (arityIso J face select selects X).forward.apply (((theory J face select selects).includeGuard X).val.apply point) =
      ((guardIso J face select selects X).forward.apply point).val := rfl

/-- The original boundary actually reads the slot chosen in the
    current profile, with the same original clock and member cube. -/
theorem boundary_reads {d : Nat} (point : (Guard J face select selects X).At d) :
    ((theory J face select selects).boundary X).val.apply point =
        ((guardIso J face select selects X).forward.apply point).val.2
          (selectedIndex J face select selects X ((guardIso J face select selects X).forward.apply point)) := by
  let table := point.val.val.2
  let clock : table.1 = point.val.val.1.2 := congrArg Sigma.fst point.val.property
  let old : (faceContext face).At d := ⟨point.val.val.1.2, point.property⟩
  let named := (guardIso J face select selects X).forward.apply point
  let canonical : (faceContext face).At d := ⟨named.val.1, named.property⟩
  have clock_eq : old = canonical := Subtype.ext clock.symm
  let slot := select.apply canonical
  have atName : (q J).apply slot = table.1 := congrArg (fun map => map.apply canonical) selects
  have atIdentity : (q J).apply slot = (Profiles P C).restrict table.1 CubeSub.identity :=
    atName.trans ((Profiles P C).identity table.1).symm
  have slotReads := (topSlot_restrict J table.1 CubeSub.identity slot atIdentity)
  have chosen : select.apply old = topSlot J table.1 (chosenIndex J atIdentity) :=
    (congrArg select.apply clock_eq).trans
      (slotReads.symm.trans ((Slots J C).identity (topSlot J table.1 (chosenIndex J atIdentity))))
  have atOld : (q J).apply (select.apply old) = table.1 :=
    (congrArg (fun map => map.apply old) selects).trans clock.symm
  exact congrArg (fun value : (Product X.total (Slots J C)).At d => value.1)
    (evaluate_eq (first := table) (next := table) rfl chosen atOld rfl)

end Boundary

section Continuity

variable {I : DirectedStages.{u}} (system : Diagram Index.{u} I)

/-- The chosen profile alone supplies the stage bound. No finiteness
    condition on the set of profiles or generalized substitutions is
    needed. -/
theorem input_continuous (bounded : ∀ profile, I.HasCommonBound (J profile)) :
    (system.cocone.map (theory J face select selects).input).Pointwise := by
  let chart := arityIso J face select selects
  let F := (theory J face select selects).input
  have injective {X : Object Index.{u}} {d : Nat} : Function.Injective (@(chart X).forward.apply d) :=
    fun first next same => ((chart X).backward_forward first).symm.trans
      ((congrArg (chart X).backward.apply same).trans ((chart X).backward_forward next))
  have read {X Y : Object Index.{u}} {d : Nat} (move : Move X Y) (term : (F.obj X).total.At d) :=
    congrArg (fun map => map.apply term) (arityIso_change J face select selects move)
  constructor
  · intro d point
    let observed := (chart system.colimit).forward.apply point
    let represented (slot : J (branch observed.1)) := system.chain.represented (observed.2 slot)
    let owner (slot : J (branch observed.1)) : I.Stage := Classical.choose (represented slot)
    let entry (slot : J (branch observed.1)) : (system.objects (owner slot)).total.At d :=
      Classical.choose (Classical.choose_spec (represented slot))
    have retained (slot : J (branch observed.1)) : (system.leg (owner slot)).val.apply (entry slot) = observed.2 slot :=
      Classical.choose_spec (Classical.choose_spec (represented slot))
    obtain ⟨common, bound⟩ := bounded (branch observed.1) owner
    let atCommon : (Coordinates J C (system.objects common).total).At d :=
      ⟨observed.1, fun slot => (system.move (bound slot)).val.apply (entry slot)⟩
    refine ⟨common, (chart (system.objects common)).backward.apply atCommon, injective ?_⟩
    change (chart system.colimit).forward.apply ((F.map (system.leg common)).val.apply _) = observed
    have named : (mapValues J (system.leg common).val).apply atCommon = observed :=
      Sigma.ext rfl (heq_of_eq (funext fun slot =>
        (congrArg (fun map => map.val.apply (entry slot)) (system.leg_commutes (bound slot))).trans (retained slot)))
    exact (read (system.leg common) _).trans
      ((congrArg (mapValues J (system.leg common).val).apply ((chart (system.objects common)).forward_backward atCommon)).trans named)
  · intro a b d first next same
    let firstRead := (chart (system.objects a)).forward.apply first
    let nextRead := (chart (system.objects b)).forward.apply next
    have readEq :
        (mapValues J (system.leg a).val).apply firstRead = (mapValues J (system.leg b).val).apply nextRead :=
      (read (system.leg a) first).symm.trans
        ((congrArg (chart system.colimit).forward.apply same).trans (read (system.leg b) next))
    have headers : firstRead.1 = nextRead.1 := congrArg Sigma.fst readEq
    let movedSlot (slot : J (branch firstRead.1)) : J (branch nextRead.1) :=
      (congrArg branch headers) ▸ slot
    let witness (slot : J (branch firstRead.1)) := (system.chain.inclusion_equal_iff
      (firstRead.2 slot) (nextRead.2 (movedSlot slot))).mp (values_eq J readEq slot)
    let commonOf (slot : J (branch firstRead.1)) : I.Stage := Classical.choose (witness slot)
    obtain ⟨common, joined⟩ := bounded (branch firstRead.1) commonOf
    obtain ⟨earlier, fromA, fromB⟩ := I.upper a b
    obtain ⟨later, fromEarlier, fromCommon⟩ := I.upper earlier common
    let advanceA := I.trans fromA fromEarlier
    let advanceB := I.trans fromB fromEarlier
    refine ⟨later, advanceA, advanceB, injective ?_⟩
    have matching : (mapValues J (system.move advanceA).val).apply firstRead =
        (mapValues J (system.move advanceB).val).apply nextRead := by
      apply coordinate_ext J headers
      intro slot
      obtain ⟨liftA, liftB, sameAt⟩ := Classical.choose_spec (witness slot)
      let push := I.trans (joined slot) fromCommon
      exact (system.chain.compose liftA push (firstRead.2 slot)).symm.trans
        ((congrArg (system.move push).val.apply sameAt).trans (system.chain.compose liftB push (nextRead.2 (movedSlot slot))))
    exact (read (system.move advanceA) first).trans
      (matching.trans (read (system.move advanceB) next).symm)

theorem guard_continuous (bounded : ∀ profile, I.HasCommonBound (J profile)) :
    (system.cocone.map (theory J face select selects).guard).Pointwise := by
  let unguarded := input_continuous J face select selects system bounded
  constructor
  · intro d point
    obtain ⟨stage, earlier, accepted⟩ := unguarded.represented point.val
    have name : earlier.val.1.2 = point.val.val.1.2 := congrArg (fun item => item.val.1.2) accepted
    refine ⟨stage, ⟨earlier, ?_⟩, Subtype.ext accepted⟩
    change face.Holds earlier.val.1.2
    exact name.symm ▸ (show face.Holds point.val.val.1.2 from point.property)
  · intro a b d first next same
    obtain ⟨stage, fromA, fromB, exactEarlier⟩ := unguarded.equalized first.val next.val (congrArg Subtype.val same)
    exact ⟨stage, fromA, fromB, Subtype.ext exactEarlier⟩

end Continuity

section Compiled

open SignatureNativePrefixArityContinuity (finiteBound)

abbrev compiled : Rule entry motions := SignatureNativeCompiledTableTower.rule (q J) face select selects

variable (model : Model Index.{u})

def firstChart : FirstStageChart (compiled J face select selects) model (theory J face select selects) :=
  SignatureNativeCompiledTableTower.firstChart (q J) face select selects model

/-- Each profile separately admits a finite enumeration. Neither a
    global bound on arity nor a finite set of profiles is required. -/
abbrev FiniteProfiles : Prop := ∀ profile, ∃ (n : Nat) (enumerate : Fin n → J profile), ∀ slot, ∃ i, enumerate i = slot

theorem finite_bounds {I : DirectedStages.{u}} (finite : FiniteProfiles J) :
    ∀ profile, I.HasCommonBound (J profile) := by
  intro profile
  obtain ⟨n, enumerate, covers⟩ := finite profile
  exact finiteBound enumerate covers

variable {O : OrdinalShape.{u}} (start : O.Index) (noLast : ∀ stage, ∃ later, O.before stage later)

abbrev history := SignatureNativePrefixRecursiveCellTower.Ordinal.FromStage.history
  (O := O) (theory J face select selects) (firstChart J face select selects model).stage start

/-- The original compiled history completes directly using the finite
    bound at each profile appearing in the actual table. -/
def completion (finite : FiniteProfiles J) :
    (history J face select selects model start).Complete :=
  let before := (history J face select selects model start).before
  SignatureNativePrefixRecursiveCellTower.Ordinal.FromStage.completion
    (theory J face select selects) (firstChart J face select selects model).stage start noLast
    (input_continuous J face select selects before (finite_bounds J finite))
    (guard_continuous J face select selects before (finite_bounds J finite))

end Compiled

end
end NatCubical.Glue.Sections.SignatureNativeCompiledProfileTables
