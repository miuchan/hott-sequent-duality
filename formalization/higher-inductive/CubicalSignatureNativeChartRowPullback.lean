import CubicalSignatureStrictRowSectionTransport
import CubicalSignatureConsequentPullbacks

namespace NatCubical.Glue.Sections.SignatureNativeChartRowPullback

open PrincipalMatching PrincipalMatching.DecodedConstructors LedgerIteration ScheduledTarget
open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)

universe m

noncomputable section

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {sig : Signature J}

/-- A native context is a parameter presheaf, unchanged by the signature's
structural sort arrows. -/
def parameters (Γ : Presheaf.{m}) : Diagram.{m,m,m} J where
  carrier _ := Γ
  arrow _ := Map.identityMap Γ
  identity _ := rfl
  compose _ _ _ := rfl

def parameterMap {Γ Δ : Presheaf.{m}} (change : Map Δ Γ) :
    DiagramMap (parameters (J := J) Δ) (parameters Γ) where
  component _ := change
  commutes _ _ := rfl

/-- The native coordinate of each retained slot is a restriction of the
row's whole output parameter, in the actual grades of the checked head. -/
abbrev Coordinates (sig : Signature J) :=
  ∀ (op : sig.Operation) (slot : (sig.head op).inputs.scope.Variable),
    CubeSub (sig.head op).cube ((sig.head op).inputs.scope.cube slot)

variable (coordinates : Coordinates sig)

def parameterRows (Γ : Presheaf.{m}) :
    RowImage.Rows (sig.profile C) (parameters Γ) where
  Row op := Γ.At (sig.head op).cube
  input {op} value slot := Γ.restrict value (coordinates op slot)
  output value := value

def strictChange {Γ Δ : Presheaf.{m}} (change : Map Δ Γ) :
    RowImage.Strict (parameterRows (C := C) coordinates Δ) (parameterRows coordinates Γ) :=
  ⟨parameterMap change, ⟨fun value => change.apply value,
    fun {op} value slot => change.natural value (coordinates op slot), fun _ => rfl⟩⟩

theorem strictChange_comp {Γ Δ Θ : Presheaf.{m}} (first : Map Θ Δ) (next : Map Δ Γ) :
    strictChange (C := C) coordinates (first.thenMap next) =
      (strictChange coordinates first).thenMap (strictChange coordinates next) := rfl

/-- A parameter table is functional exactly when the written coordinates
distinguish whole parameters of the declared output grade. -/
def Recoverable (Γ : Presheaf.{m}) : Prop :=
  ∀ (op : sig.Operation) (first next : Γ.At (sig.head op).cube),
    (∀ slot, Γ.restrict first (coordinates op slot) = Γ.restrict next (coordinates op slot)) → first = next

theorem recoverable_iff_functional (Γ : Presheaf.{m}) :
    Recoverable coordinates Γ ↔ TargetEvaluation.Functional (parameterRows (C := C) coordinates Γ) :=
  ⟨fun exactAt {_} first next same => exactAt _ first next same,
    fun functional _ first next same => functional first next same⟩

theorem recoverable_iff_separated (Γ : Presheaf.{m}) :
    Recoverable coordinates Γ ↔ RowImage.Separated (parameterRows (C := C) coordinates Γ) :=
  ⟨fun exactAt {_} first next same => exactAt _ first next same,
    fun separated _ first next same => separated first next same⟩

private theorem recover_identity {Γ : Presheaf.{m}} {d e : Nat} (sub : CubeSub d e)
    (same : e = d) (atIdentity : (same ▸ sub : CubeSub d d) = CubeSub.identity) (first next : Γ.At d)
    (observed : Γ.restrict first sub = Γ.restrict next sub) : first = next := by
  cases same
  cases atIdentity
  exact (Γ.identity first).symm.trans (observed.trans (Γ.identity next))

theorem recoverable_of_identity_slot {Γ : Presheaf.{m}}
    (anchor : ∀ op, ∃ (slot : (sig.head op).inputs.scope.Variable)
      (same : (sig.head op).inputs.scope.cube slot = (sig.head op).cube),
      (same ▸ coordinates op slot : CubeSub (sig.head op).cube (sig.head op).cube) = CubeSub.identity) :
    Recoverable coordinates Γ := by
  intro op first next observed
  obtain ⟨slot, grade, identity⟩ := anchor op
  exact recover_identity (coordinates op slot) grade identity first next (observed slot)

/-- Two distinct native parameters of the result degree obstruct
functionality at a nullary operation. -/
theorem not_recoverable_nullary {Γ : Presheaf.{m}} (op : sig.Operation)
    (empty : ∀ _slot : (sig.head op).inputs.scope.Variable, False)
    (first next : Γ.At (sig.head op).cube) (distinct : first ≠ next) :
    ¬ Recoverable coordinates Γ :=
  fun recover => distinct (recover op first next fun slot => (empty slot).elim)

section Pullback

variable {Γ Δ : Presheaf.{m}} {X : Diagram.{m,m,m} J}
  {seed : RowImage.Rows (sig.profile C) X}
  (anchor : RowImage.Strict seed (parameterRows coordinates Γ))
  (change : Map Δ Γ) (recover : Recoverable coordinates Γ)

set_option hygiene false in
local notation "Changed" => strictChange (C := C) coordinates change
set_option hygiene false in
local notation "Common" => (recoverable_iff_functional (C := C) coordinates Γ).mp recover

abbrev carrier := DiagramPullback.diagram anchor.1 (Changed).1

def pullback : RowImage.Rows (sig.profile C) (carrier coordinates anchor change) :=
  DemandInterpretation.Pullback.records anchor.2 (Changed).2 (Common)

def projectSeed : RowImage.Strict (pullback coordinates anchor change recover) seed :=
  ⟨DiagramPullback.left anchor.1 (Changed).1, DemandInterpretation.Pullback.leftRows anchor.2 (Changed).2 (Common)⟩

def projectParameter : RowImage.Strict (pullback coordinates anchor change recover) (parameterRows coordinates Δ) :=
  ⟨DiagramPullback.right anchor.1 (Changed).1, DemandInterpretation.Pullback.rightRows anchor.2 (Changed).2 (Common)⟩

/-- Compatible arguments in the pair table determine the full
original native parameter. -/
theorem parameter_agrees {op : sig.Operation} (row : (pullback coordinates anchor change recover).Row op) :
    anchor.2.row row.left = change.apply row.right :=
  (anchor.2.output row.left).trans (DemandInterpretation.Pullback.output_agrees anchor.2 (Changed).2 (Common) row)

include recover in
theorem compatible_iff {op : sig.Operation} (original : seed.Row op) (parameter : Δ.At (sig.head op).cube) :
    (∀ slot,
      (anchor.1.component ((sig.head op).inputs.scope.sort slot)).apply (seed.input original slot) =
        change.apply (Δ.restrict parameter (coordinates op slot))) ↔
      anchor.2.row original = change.apply parameter := by
  constructor
  · intro tuple
    exact recover op _ _ fun slot => (anchor.2.input original slot).trans
      ((tuple slot).trans (change.natural parameter (coordinates op slot)).symm)
  · intro exactParameter slot
    exact (anchor.2.input original slot).symm.trans
      ((congrArg (fun value => Γ.restrict value (coordinates op slot)) exactParameter).trans
        (change.natural parameter (coordinates op slot)))

/-- Pair one actual original row with a new parameter certified by the
literal chart equation. -/
def pullRow {op : sig.Operation} (original : seed.Row op) (parameter : Δ.At (sig.head op).cube)
    (exactParameter : anchor.2.row original = change.apply parameter) :
    (pullback coordinates anchor change recover).Row op :=
  ⟨original, parameter, (compatible_iff coordinates anchor change recover original parameter).mpr exactParameter⟩

theorem pullRow_projections {op : sig.Operation} (original : seed.Row op) (parameter : Δ.At (sig.head op).cube)
    (exactParameter : anchor.2.row original = change.apply parameter) :
    (projectSeed coordinates anchor change recover).2.row (pullRow coordinates anchor change recover original parameter exactParameter) = original ∧
    (projectParameter coordinates anchor change recover).2.row (pullRow coordinates anchor change recover original parameter exactParameter) = parameter :=
  ⟨rfl, rfl⟩

/-- Only parameters over a chart image that occurs in an original
row need to be distinguished in the pulled model. -/
def RecoverableOverSeed : Prop :=
  ∀ (op : sig.Operation) (original : seed.Row op) (first next : Δ.At (sig.head op).cube),
    anchor.2.row original = change.apply first → anchor.2.row original = change.apply next →
      (∀ slot, Δ.restrict first (coordinates op slot) = Δ.restrict next (coordinates op slot)) → first = next

/-- The fibre criterion is exact. Original functionality identifies the
original outputs and the changed parameter is recovered in that fibre. -/
theorem functional_iff (originalFunctional : TargetEvaluation.Functional seed) :
    TargetEvaluation.Functional (pullback coordinates anchor change recover) ↔
      RecoverableOverSeed coordinates anchor change := by
  constructor
  · intro actual op original first next oldAt newAt inputs
    let left := pullRow coordinates anchor change recover original first oldAt
    let right := pullRow coordinates anchor change recover original next newAt
    exact congrArg (fun cube => cube.val.2) (actual left right fun slot => Subtype.ext (Prod.ext rfl (inputs slot)))
  · intro recoverFibre op first next inputs
    have outputs := originalFunctional first.left next.left (fun slot => congrArg (fun pair => pair.val.1) (inputs slot))
    have indices : anchor.2.row first.left = anchor.2.row next.left :=
      (anchor.2.output first.left).trans ((congrArg (anchor.1.component _).apply outputs).trans
        (anchor.2.output next.left).symm)
    have native := recoverFibre op first.left first.right next.right
      (parameter_agrees coordinates anchor change recover first)
      (indices.trans (parameter_agrees coordinates anchor change recover next))
      (fun slot => congrArg (fun pair => pair.val.2) (inputs slot))
    exact Subtype.ext (Prod.ext outputs native)

/-- A nullary original constructor with two distinct parameter lifts
prevents the literal pair-table pullback from being functional. -/
theorem not_functional_nullary {op : sig.Operation} (original : seed.Row op)
    (empty : ∀ _slot : (sig.head op).inputs.scope.Variable, False)
    (first next : Δ.At (sig.head op).cube) (distinct : first ≠ next)
    (oldAt : anchor.2.row original = change.apply first) (newAt : anchor.2.row original = change.apply next) :
    ¬ TargetEvaluation.Functional (pullback coordinates anchor change recover) := by
  intro actual
  let left := pullRow coordinates anchor change recover original first oldAt
  let right := pullRow coordinates anchor change recover original next newAt
  exact distinct (congrArg (fun cube => cube.val.2) (actual left right (fun slot => (empty slot).elim)))

theorem projections_commute :
    composeMap (projectSeed coordinates anchor change recover).1 anchor.1 =
      composeMap (projectParameter coordinates anchor change recover).1 (Changed).1 :=
  DiagramPullback.commutes anchor.1 (Changed).1

theorem strict_square :
    (projectSeed coordinates anchor change recover).thenMap anchor =
      (projectParameter coordinates anchor change recover).thenMap (Changed) :=
  RowImage.Strict.ext ((recoverable_iff_separated (C := C) coordinates Γ).mp recover)
    (projections_commute coordinates anchor change recover)

theorem separated (old : RowImage.Separated seed) (current : Recoverable coordinates Δ) :
    RowImage.Separated (pullback coordinates anchor change recover) := by
  intro op first next same
  have left : first.left = next.left := old _ _ fun slot => congrArg (fun pair => pair.val.1) (same slot)
  have right : first.right = next.right := current op _ _ fun slot => congrArg (fun pair => pair.val.2) (same slot)
  cases first
  cases next
  cases left
  cases right
  rfl

section Lift

variable {W : Diagram.{m,m,m} J} {rows : RowImage.Rows (sig.profile C) W}
  (toOld : RowImage.Strict rows seed) (toNew : RowImage.Strict rows (parameterRows coordinates Δ))
  (square : composeMap toOld.1 anchor.1 = composeMap toNew.1 (Changed).1)

def lift : RowImage.Strict rows (pullback coordinates anchor change recover) :=
  ⟨DiagramPullback.lift anchor.1 (Changed).1 toOld.1 toNew.1 square,
    DemandInterpretation.Pullback.liftRows anchor.2 (Changed).2 (Common) toOld.2 toNew.2 square⟩

theorem lift_projects_seed :
    (lift coordinates anchor change recover toOld toNew square).thenMap (projectSeed coordinates anchor change recover) = toOld :=
  rfl

theorem lift_projects_parameter :
    (lift coordinates anchor change recover toOld toNew square).thenMap
      (projectParameter coordinates anchor change recover) = toNew := rfl

end Lift

/-- The actual mixed guard checks split into the two pulled coordinates. -/
theorem guard_iff {scope : DemandScope.{m,m,m} J} (env : scope.Env (carrier coordinates anchor change))
    (test : DemandTest (sig.profile C) scope) :
    test.Holds (pullback coordinates anchor change recover) env ↔
      test.Holds seed (env.map (projectSeed coordinates anchor change recover).1) ∧
        test.Holds (parameterRows coordinates Δ) (env.map (projectParameter coordinates anchor change recover).1) :=
  DemandInterpretation.Pullback.holds_iff anchor.2 (Changed).2 (Common) test

/-- The native pullback has the same checked guards when both component
tables are full at the actual changed parameter. -/
theorem full (domains : Signature.Domains sig)
    (original : FullTarget seed (domains.templates C))
    (newParameters : FullTarget (parameterRows coordinates Δ) (domains.templates C)) :
    FullTarget (pullback coordinates anchor change recover) (domains.templates C) :=
  DemandInterpretation.Pullback.full anchor.2 (Changed).2 (Common) original newParameters

theorem computes (written : Signature.Presentation sig)
    (original : written.RowsCompute (C := C) seed) (newParameters : written.RowsCompute (C := C) (parameterRows coordinates Δ)) :
    written.RowsCompute (C := C) (pullback coordinates anchor change recover) :=
  ConsequentLaws.pullback_computes written anchor.2 (Changed).2 (Common) original newParameters

end Pullback

section Composition

variable {Γ Δ Θ : Presheaf.{m}} {X : Diagram.{m,m,m} J}
  {seed : RowImage.Rows (sig.profile C) X}
  (anchor : RowImage.Strict seed (parameterRows coordinates Γ))
  (change : Map Δ Γ) (recover : Recoverable coordinates Γ)
  (next : Map Θ Δ) (recoverNext : Recoverable coordinates Δ)

set_option hygiene false in
local notation "Old" => projectSeed coordinates anchor change recover
set_option hygiene false in
local notation "Param" => projectParameter coordinates anchor change recover
set_option hygiene false in
local notation "TwiceOld" => projectSeed coordinates (Param) next recoverNext
set_option hygiene false in
local notation "TwiceParam" => projectParameter coordinates (Param) next recoverNext
set_option hygiene false in
local notation "DirectOld" => projectSeed coordinates anchor (next.thenMap change) recover
set_option hygiene false in
local notation "DirectParam" => projectParameter coordinates anchor (next.thenMap change) recover
set_option hygiene false in
local notation "Twice" => pullback coordinates (Param) next recoverNext
set_option hygiene false in
local notation "Direct" => pullback coordinates anchor (next.thenMap change) recover

private theorem flatten_square :
    composeMap ((TwiceOld).thenMap (Old)).1 anchor.1 =
      composeMap (TwiceParam).1 (strictChange (C := C) coordinates (next.thenMap change)).1 :=
  DiagramMap.ext_components fun _ _ point =>
    point.val.1.property.symm.trans (congrArg change.apply point.property.symm)

/-- Compose actual chart changes by discarding the uniquely determined
intermediate native parameter. -/
def flatten : RowImage.Strict (Twice) (Direct) :=
  lift coordinates anchor (next.thenMap change) recover ((TwiceOld).thenMap (Old)) (TwiceParam)
    (flatten_square coordinates anchor change recover next recoverNext)

private def intermediate :
    RowImage.Strict (Direct) (pullback coordinates anchor change recover) :=
  lift coordinates anchor change recover (DirectOld) ((DirectParam).thenMap (strictChange (C := C) coordinates next))
    (DiagramPullback.commutes anchor.1 (strictChange (C := C) coordinates (next.thenMap change)).1)

def nest : RowImage.Strict (Direct) (Twice) :=
  lift coordinates (Param) next recoverNext (intermediate coordinates anchor change recover next) (DirectParam) rfl

theorem flatten_over_seed :
    (flatten coordinates anchor change recover next recoverNext).thenMap (DirectOld) = (TwiceOld).thenMap (Old) :=
  rfl

theorem flatten_over_parameter :
    (flatten coordinates anchor change recover next recoverNext).thenMap (DirectParam) = (TwiceParam) := rfl

theorem nest_flatten :
    (nest coordinates anchor change recover next recoverNext).thenMap (flatten coordinates anchor change recover next recoverNext) =
      RowImage.Strict.id (Direct) := rfl

private theorem strict_eq {A B : Diagram.{m,m,m} J}
    {first : RowImage.Rows (sig.profile C) A} {second : RowImage.Rows (sig.profile C) B}
    {left right : RowImage.Strict first second} (carrierEq : left.1 = right.1)
    (rowsEq : ∀ op (row : first.Row op), left.2.row row = right.2.row row) : left = right := by
  obtain ⟨firstMap, firstRows⟩ := left
  obtain ⟨nextMap, nextRows⟩ := right
  cases carrierEq
  exact congrArg (Sigma.mk firstMap) (RowImage.Strict.row_ext rowsEq)

theorem flatten_nest :
    (flatten coordinates anchor change recover next recoverNext).thenMap (nest coordinates anchor change recover next recoverNext) =
      RowImage.Strict.id (Twice) := by
  apply strict_eq
  · apply DiagramMap.ext_components
    intro i d point
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      exact Prod.ext rfl point.property
    · rfl
  · intro op row
    have same := parameter_agrees coordinates (Param) next recoverNext row
    change row.left.right = next.apply row.right at same
    obtain ⟨⟨old, middle, firstCompat⟩, final, nextCompat⟩ := row
    change middle = next.apply final at same
    subst middle
    rfl

end Composition

section SelectedSections

open SignatureNativeBoundaryApplications (RowFamily)

variable {signature : InterleavedSignature J} (coords : Coordinates signature.lower)
  {domains : Signature.Domains signature.lower} {X : Diagram.{m,m,m} J}
  {original : RowImage.Rows (signature.lower.profile C) X}
  (originalFull : FullTarget original (domains.templates C))
  {Γ Δ : Presheaf.{m}} (anchor : RowImage.Strict original (parameterRows coords Γ))
  (change : Map Δ Γ) (recover : Recoverable coords Γ)
  {P Q : Context.{m}} (openBy : Map Q P) (op : signature.lower.Operation)
  (before : RowFamily (domains := domains) (rows := original) op (X := P))

set_option hygiene false in
local notation "Pulled" => pullback coords anchor change recover
set_option hygiene false in
local notation "ResultSort" => (signature.lower.head op).sort
set_option hygiene false in
local notation "ResultGrade" => (signature.lower.head op).cube
set_option hygiene false in
local notation "SeedProjection" => projectSeed coords anchor change recover
set_option hygiene false in
local notation "ParameterProjection" => projectParameter coords anchor change recover

/-- The new native coordinates are an actual choice of parameters
over the original selected row. No pulled model row is supplied. -/
structure SelectedParameters where
  cube : ∀ {d}, Q.At d → Δ.At ResultGrade
  stable : ∀ {d e} (point : Q.At d) (sub : CubeSub d e), cube (Q.restrict point sub) = cube point
  chart : ∀ {d} (point : Q.At d), anchor.2.row (before.row originalFull (openBy.apply point)).val = change.apply (cube point)

variable (selected : SelectedParameters coords originalFull anchor change openBy op before)
  (pulledFull : FullTarget (Pulled) (domains.templates C))

def SelectedParameters.row {d : Nat} (point : Q.At d) : (Pulled).Row op :=
  pullRow coords anchor change recover (before.row originalFull (openBy.apply point)).val (selected.cube point)
    (selected.chart point)

/-- Construct the actual stable family on the pulled-back ordinary model
from the old chosen tuple and the new native coordinates. -/
def SelectedParameters.family : RowFamily (domains := domains) (rows := Pulled) op (X := Q) where
  inputs point slot := (Pulled).input (selected.row coords originalFull anchor change recover openBy op before point) slot
  admitted point := (domains.argument_fibres_iff_rows C (Pulled) pulledFull op _).mpr
    ⟨selected.row coords originalFull anchor change recover openBy op before point, fun _ => rfl⟩
  stable point sub := by
    funext slot
    apply Subtype.ext
    apply Prod.ext
    · let current := before.row originalFull (openBy.apply point)
      let next := before.row originalFull (openBy.apply (Q.restrict point sub))
      exact (next.property slot).trans
        ((congrFun ((congrArg (fun value => before.inputs value) (openBy.natural point sub).symm).trans
          (before.stable (openBy.apply point) sub)) slot).trans (current.property slot).symm)
    · exact congrArg (fun value => Δ.restrict value (coords op slot)) (selected.stable point sub)
  parameter := openBy.thenMap before.parameter

set_option hygiene false in
local notation "After" => selected.family coords originalFull anchor change recover openBy op before pulledFull

theorem SelectedParameters.output {d : Nat} (point : Q.At d) :
    (Pulled).output ((After).row pulledFull point).val =
      (Pulled).output (selected.row coords originalFull anchor change recover openBy op before point) :=
  pulledFull.functional _ _ ((After).row pulledFull point).property

/-- The entire ordinary section after native pullback projects to the
precomposed source section. The chosen pair is an actual row. -/
theorem SelectedParameters.old_result :
    ((After).result pulledFull).thenMap ((SeedProjection).1.component ResultSort) =
      openBy.thenMap (before.result originalFull) := by
  apply Map.equal_of_apply_eq
  intro d point
  let chosen := selected.row coords originalFull anchor change recover openBy op before point
  let parameter := before.parameter.apply (openBy.apply point)
  change ((SeedProjection).1.component ResultSort).apply
    ((nameMap ((Pulled).output ((After).row pulledFull point).val)).apply parameter) = _
  rw [selected.output coords originalFull anchor change recover openBy op before pulledFull point]
  exact congrArg (fun map => map.apply parameter)
    (nameMap_natural ((SeedProjection).1.component ResultSort) ((Pulled).output chosen))

/-- The second projection names the chosen new native coordinate, with
the same incoming cubical parameter as the original result. -/
theorem SelectedParameters.new_result {d : Nat} (point : Q.At d) :
    ((ParameterProjection).1.component ResultSort).apply (((After).result pulledFull).apply point) =
      (nameMap (selected.cube point)).apply (before.parameter.apply (openBy.apply point)) := by
  let chosen := selected.row coords originalFull anchor change recover openBy op before point
  let parameter := before.parameter.apply (openBy.apply point)
  change ((ParameterProjection).1.component ResultSort).apply
    ((nameMap ((Pulled).output ((After).row pulledFull point).val)).apply parameter) = _
  rw [selected.output coords originalFull anchor change recover openBy op before pulledFull point]
  exact congrArg (fun map => map.apply parameter)
    (nameMap_natural ((ParameterProjection).1.component ResultSort) ((Pulled).output chosen))

open SignatureInferredResultRealization (terminal name forget_name)
open SignatureStrictRowSectionTransport (moveMember)

/-- Read the same native ordinary name whether we first form the
paired row section or first substitute the original result. -/
theorem SelectedParameters.old_member
    (pullKan : Kan Cofibrations.original (terminal ((carrier coords anchor change).carrier ResultSort)))
    (oldKan : Kan Cofibrations.original (terminal (X.carrier ResultSort))) :
    moveMember pullKan oldKan (Map.identityMap Q) ((SeedProjection).1.component ResultSort)
        ((After).member pulledFull pullKan) =
      name oldKan (openBy.thenMap (before.result originalFull)) := by
  unfold moveMember RowFamily.member
  rw [forget_name]
  exact congrArg (name oldKan) (selected.old_result coords originalFull anchor change recover openBy op before pulledFull)

end SelectedSections

end

end NatCubical.Glue.Sections.SignatureNativeChartRowPullback
