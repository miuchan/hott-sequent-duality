import CubicalSignaturePrintedUnionTyping
import CubicalSignatureOrderedPrefixFamilies

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrintedRawCompiler.PrintedDependentChains.PrintedPrefixLimits.PrintedUnionColimit

open LedgerIteration ConstructorCharts ScheduledTarget
open OrderedUnion
open PrintedUnion (catalogue written observedAt)

universe m

section Printed

variable {Label Var Token Initial Fresh : Type m} {S : DirectedStages.{m}}
  [DecidableEq Label] [DecidableEq Var] [DecidableEq Token] [DecidableEq Initial] [DecidableEq Fresh]
  (raw : NumericSortCompiler.Table Label) (bounded : raw.InBounds) (laws : (raw.restore bounded).Laws)
  (C : DiagramChain.{m,m,m,m} S ((raw.restore bounded).category laws))
  (start : State (Var := Var) (Token := Token) raw bounded laws C Initial)
  (blocks : ∀ n, Block Label Var Token Initial Fresh n)
  (accepted : ∀ n, (execute raw bounded laws C start blocks n).isSome)

set_option hygiene false in
local notation "J" => (raw.restore bounded).category laws
set_option hygiene false in
local notation "Book" => catalogue raw bounded laws C start blocks accepted
set_option hygiene false in
local notation "Whole" => written raw bounded laws C start blocks accepted

variable {X : Diagram.{m,m,m} J} (seed : (Book).AtRows C 0 X)

set_option hygiene false in
local notation "Seed" => (⟨X, seed⟩ : FiniteSequential.Prefix (C := C) (catalogue := (Book)) 0)
set_option hygiene false in
local notation "Typing" => PrintedUnion.cumulative_typing raw bounded laws C start blocks accepted
  (PrintedUnionTyping.birth_typed raw bounded laws C start blocks accepted)

/-- The strictly coherent family of free completions of the
    cumulative presentations read from the actual compiled prefixes. -/
noncomputable def prefixes : PrefixFamilies.Family (Whole) seed :=
  PrefixFamilies.canonical (Whole) seed (Typing)

noncomputable def union : FiniteSequential.UnionModel (Whole) (Seed) :=
  PrefixFamilies.canonicalUnion (Whole) seed (Typing)

set_option hygiene false in
local notation "PrefixModels" => prefixes raw bounded laws C start blocks accepted seed
set_option hygiene false in
local notation "Union" => union raw bounded laws C start blocks accepted seed

noncomputable def comparison : PrefixFamilies.Family.Hom (PrefixModels)
    (PrefixFamilies.constantTarget (Whole) seed (Union)) :=
  PrefixFamilies.initialMap (Whole) seed (Typing) (PrefixFamilies.constantTarget (Whole) seed (Union))

/-- A genuinely pointwise directed system of the prefix model
    carriers, carrying their chosen strict transition maps. -/
noncomputable def carriers : DiagramChain.{m,m,m,0} DirectedStages.natural J where
  stage n := ((PrefixModels).model n).carrier
  advance le := ((PrefixModels).arrow le).map
  identity {n i _d} value :=
    congrArg (fun map : DiagramMap (((PrefixModels).model n).carrier) (((PrefixModels).model n).carrier) =>
      (map.component i).apply value) ((PrefixModels).arrow_identity n)
  compose first next value :=
    congrArg (fun map => (map.component _).apply value) ((PrefixModels).arrow_comp first next)

set_option hygiene false in
local notation "Carriers" => carriers raw bounded laws C start blocks accepted seed

noncomputable def carrierCocone : (Carriers).Cocone (Union).carrier where
  maps := (comparison raw bounded laws C start blocks accepted seed).map
  compatible le value :=
    congrArg (fun map => (map.component _).apply value)
      ((comparison raw bounded laws C start blocks accepted seed).natural le)

noncomputable def carrierComparison : DiagramMap (Carriers).colimit (Union).carrier :=
  (carrierCocone raw bounded laws C start blocks accepted seed).factor

theorem carrierComparison_on_prefix (n : Nat) :
    composeMap ((Carriers).inclusion n) (carrierComparison raw bounded laws C start blocks accepted seed) =
      (comparison raw bounded laws C start blocks accepted seed).map n := by
  apply DiagramMap.ext_components
  intro i d value
  exact (carrierCocone raw bounded laws C start blocks accepted seed).factor_include value

/-- The strict cocone is universal against full union models on any
    common target carrier, with their specified original seed maps. -/
theorem strict_cocone_initial
    (target : FiniteSequential.UnionModel (Whole) (Seed))
    (cone : PrefixFamilies.Family.Hom (PrefixModels)
      (PrefixFamilies.constantTarget (Whole) seed target)) :
    ∃ lift : PrefixFamilies.UnionHom (Whole) seed (Union) target,
      PrefixFamilies.factorCocone (Whole) seed (Typing) lift = cone ∧
      ∀ other : PrefixFamilies.UnionHom (Whole) seed (Union) target, other = lift :=
  PrefixFamilies.cocone_initial (Whole) seed (Typing)
    (PrefixFamilies.canonicalUnion_initial (Whole) seed (Typing)) target cone


section Factors

variable (target : FiniteSequential.UnionModel (Whole) (Seed))
  (f : DiagramMap (Carriers).colimit target.carrier)

set_option hygiene false in
local notation "Strict(" map ")" => PrefixFamilies.factorCocone (Whole) seed (Typing) map
set_option hygiene false in
local notation "Down(" n ")" => composeMap ((Carriers).inclusion n) f
set_option hygiene false in
local notation "RowsAt(" n ")" => Catalogue.restrict n target.rows

/-- A map out of the pointwise carrier colimit factors through the
    canonical union by a strict seeded map exactly when its literal
    prefix components preserve rows and the original seed. -/
theorem strict_carrier_factor_iff :
    (∃ lift : PrefixFamilies.UnionHom (Whole) seed (Union) target,
      composeMap (carrierComparison raw bounded laws C start blocks accepted seed) lift.val = f) ↔
    ∀ n, Nonempty (DemandInterpretation.Map ((PrefixModels).model n).rows (RowsAt(n)) (Down(n))) ∧
      composeMap ((PrefixModels).unit n) (Down(n)) = target.unit := by
  constructor
  · rintro ⟨lift,rfl⟩ n
    have same : composeMap ((Carriers).inclusion n)
        (composeMap (carrierComparison raw bounded laws C start blocks accepted seed) lift.val) =
          (Strict(lift)).map n :=
      congrArg (fun first => composeMap first lift.val)
        (carrierComparison_on_prefix raw bounded laws C start blocks accepted seed n)
    exact ⟨same.symm ▸ (Strict(lift)).strict n, same.symm ▸ (Strict(lift)).agrees n⟩
  · intro checked
    let cone : PrefixFamilies.Family.Hom (PrefixModels) (PrefixFamilies.constantTarget (Whole) seed target) :=
      { map := fun n => Down(n)
        strict := fun n => (checked n).1
        agrees := fun n => (checked n).2
        natural := by
          intro n k le
          apply DiagramMap.ext_components
          intro i d value
          exact congrArg ((f.component i).apply) ((Carriers).include_move le value) }
    obtain ⟨lift, factor, _⟩ := strict_cocone_initial raw bounded laws C start blocks accepted seed target cone
    refine ⟨lift, ?_⟩
    apply DiagramMap.ext_components
    intro i d value
    obtain ⟨n, representative, rfl⟩ := (Carriers).represented value
    have visible := carrierComparison_on_prefix raw bounded laws C start blocks accepted seed n
    have observed := congrArg (fun maps => (maps.component i).apply representative) visible
    have actual := congrArg (fun morphism => ((morphism.map n).component i).apply representative) factor
    exact (congrArg ((lift.val.component i).apply) observed).trans actual

end Factors


private def selectedOp {op : (Book).signature.Operation} {n : Nat}
    (visible : (Book).birth op ≤ n) : ((Book).signatureAt n).Operation :=
  (Book).includeOperation visible ((Book).atBirth op)

/-- A proposed model on the pointwise carrier colimit, requiring
    every row to have a representative in a finite prefix. -/
structure ColimitRows where
  rows : (Book).UnionRows C (Carriers).colimit
  full : FullTarget rows ((Whole).unionDomains.templates C)
  computes : (Whole).union.RowsCompute rows
  unit : DiagramMap X (Carriers).colimit
  unitRows : DemandInterpretation.Map seed (Catalogue.restrict 0 rows) unit
  inclusions : ∀ n, DemandInterpretation.Map ((PrefixModels).model n).rows (Catalogue.restrict n rows) ((Carriers).inclusion n)
  agrees : ∀ n, composeMap ((PrefixModels).unit n) ((Carriers).inclusion n) = unit
  represented : ∀ op (row : rows.Row op), ∃ n, ∃ visible : (Book).birth op ≤ n,
    ∃ earlier : ((PrefixModels).model n).rows.Row (selectedOp raw bounded laws C start blocks accepted visible),
      (inclusions n).row earlier = row

set_option hygiene false in
local notation "OnColimit" => ColimitRows raw bounded laws C start blocks accepted seed

namespace ColimitRows

variable (model : OnColimit)

noncomputable def view : FiniteSequential.UnionModel (Whole) (Seed) :=
  ⟨(Carriers).colimit, model.rows, model.full, model.computes, model.unit, model.unitRows⟩

private structure Representative {op : (Book).signature.Operation} (value : model.rows.Row op) where
  depth : Nat
  visible : (Book).birth op ≤ depth
  earlier : ((PrefixModels).model depth).rows.Row (selectedOp raw bounded laws C start blocks accepted visible)
  observed : (model.inclusions depth).row earlier = value

private noncomputable def representative {op : (Book).signature.Operation} (value : model.rows.Row op) :
    Representative raw bounded laws C start blocks accepted seed model value :=
  Classical.choice (by
    obtain ⟨n, visible, row, observed⟩ := model.represented op value
    exact ⟨⟨n, visible, row, observed⟩⟩)

set_option hygiene false in
local notation "Leg" => comparison raw bounded laws C start blocks accepted seed
set_option hygiene false in
local notation "Compare" => carrierComparison raw bounded laws C start blocks accepted seed

private noncomputable def forward {op : (Book).signature.Operation} (value : model.rows.Row op) : (Union).rows.Row op :=
  let picked := representative raw bounded laws C start blocks accepted seed model value
  let carries := Classical.choice ((Leg).strict picked.depth)
  carries.row picked.earlier

/-- Represented rows make the already specified pointwise comparison
    itself strict; no additional choice of a carrier comparison is made. -/
noncomputable def comparisonRows :
    DemandInterpretation.Map model.rows (Union).rows (Compare) where
  row := forward raw bounded laws C start blocks accepted seed model
  input {op} value slot := by
    let picked := representative raw bounded laws C start blocks accepted seed model value
    let carries := Classical.choice ((Leg).strict picked.depth)
    let stageMap := model.inclusions picked.depth
    have copied := carries.input picked.earlier slot
    have seen := stageMap.input picked.earlier slot
    have maps := carrierComparison_on_prefix raw bounded laws C start blocks accepted seed picked.depth
    have valueMap := congrArg (fun f => (f.component _).apply (((PrefixModels).model picked.depth).rows.input picked.earlier slot)) maps
    have inherited : model.rows.input value slot = (((Carriers).inclusion picked.depth).component _).apply
        (((PrefixModels).model picked.depth).rows.input picked.earlier slot) :=
      (congrArg (fun row => model.rows.input row slot) picked.observed).symm.trans seen
    exact copied.trans (valueMap.symm.trans (congrArg ((Compare).component _).apply inherited.symm))
  output {op} value := by
    let picked := representative raw bounded laws C start blocks accepted seed model value
    let carries := Classical.choice ((Leg).strict picked.depth)
    let stageMap := model.inclusions picked.depth
    have copied := carries.output picked.earlier
    have seen := stageMap.output picked.earlier
    have maps := carrierComparison_on_prefix raw bounded laws C start blocks accepted seed picked.depth
    have valueMap := congrArg (fun f => (f.component _).apply (((PrefixModels).model picked.depth).rows.output picked.earlier)) maps
    have inherited : model.rows.output value = (((Carriers).inclusion picked.depth).component _).apply
        (((PrefixModels).model picked.depth).rows.output picked.earlier) :=
      (congrArg (fun row => model.rows.output row) picked.observed).symm.trans seen
    exact copied.trans (valueMap.symm.trans (congrArg ((Compare).component _).apply inherited.symm))


theorem comparison_unit :
    composeMap model.unit (Compare) = (Union).unit := by
  have first := congrArg (fun move : DiagramMap X (Carriers).colimit => composeMap move (Compare))
    (model.agrees 0).symm
  have next := congrArg (fun move : DiagramMap (((PrefixModels).model 0).carrier) (Union).carrier =>
      composeMap ((PrefixModels).unit 0) move)
    (carrierComparison_on_prefix raw bounded laws C start blocks accepted seed 0)
  exact first.trans (next.trans ((Leg).agrees 0))

private def carrierId (Y : Diagram.{m,m,m} J) : DiagramMap Y Y :=
  ⟨fun i => Map.identityMap (Y.carrier i), fun _ _ => rfl⟩

include model in
/-- Whenever the colimit of the prefix carriers has a full union model
    with stage-represented rows and its indicated seed maps, its
    canonical comparison to the free union carrier is invertible. -/
theorem comparison_isomorphism :
    ∃ inverse : DiagramMap (Union).carrier (Carriers).colimit,
      composeMap (Compare) inverse = carrierId raw bounded laws (Carriers).colimit ∧
      composeMap inverse (Compare) = carrierId raw bounded laws (Union).carrier := by
  let target := model.view raw bounded laws C start blocks accepted seed
  let identity := carrierId raw bounded laws (Carriers).colimit
  obtain ⟨lift, first⟩ := (strict_carrier_factor_iff raw bounded laws C start blocks accepted seed target identity).mpr
    (fun n => ⟨⟨model.inclusions n⟩, model.agrees n⟩)
  refine ⟨lift.val, first, ?_⟩
  let result : FiniteSequential.UnionModel.Map (Union) (Union) :=
    ⟨composeMap lift.val (Compare),
      composeRows (Classical.choice lift.property.1) (model.comparisonRows raw bounded laws C start blocks accepted seed),
      (congrArg (fun first => composeMap first (Compare)) lift.property.2).trans
        (model.comparison_unit raw bounded laws C start blocks accepted seed)⟩
  exact FiniteSequential.UnionModel.Initial.unique_maps (PrefixFamilies.canonicalUnion_initial (Whole) seed (Typing))
    result (FiniteSequential.UnionModel.Map.identity (Union))

end ColimitRows

end Printed


namespace InfinitaryObstruction

/-- Use the increasing finite ordinals as constant cubical
    presheaves, with their ordinary inclusion maps. -/
private def sort : SortCategory.{0,0} where
  Obj := Unit
  Hom _ _ := Unit
  id _ := ()
  thenDo _ _ := ()
  id_then _ := rfl
  then_id _ := rfl
  assoc _ _ _ := rfl

private def points (A : Type) : Diagram.{0,0,0} sort where
  carrier _ := {
    At _ := A
    restrict value _ := value
    identity _ := rfl
    compose _ _ _ := rfl
    congruent := by intros; rfl }
  arrow _ := ⟨fun value => value, fun _ _ => rfl⟩
  identity _ := rfl
  compose _ _ _ := rfl

def finitePoints : DiagramChain.{0,0,0,0} DirectedStages.natural sort where
  stage := fun (n : Nat) => points (Fin (n+1))
  advance le :=
    ⟨fun _ => ⟨fun value => value.castLE (Nat.succ_le_succ le), fun _ _ => rfl⟩, fun _ _ => rfl⟩
  identity _ := rfl
  compose _ _ _ := rfl

private def numbered : finitePoints.Cocone (points Nat) where
  maps := fun (a : Nat) => ⟨fun _ => ⟨fun (value : Fin (a+1)) => value.val, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  compatible _ _ := rfl

/-- One unguarded operation with countably many independent operands. -/
def signature : Signature sort where
  Constructor := Unit
  declare _ := .decoded ⟨.extend .empty Nat (fun _ => ()) (fun _ => 0), (), 0⟩

def domains : Signature.Domains signature :=
  ⟨fun _ => .extend .empty fun _ => none⟩

private theorem noGuards (op : signature.Operation) : (domains.context op).Guard → False := by
  intro guard
  rcases guard with impossible | ⟨_, absent⟩
  · exact impossible.elim
  · cases absent

def rowsAt (n : Nat) :
    DemandInterpretation (signature.profile finitePoints) (finitePoints.stage n) where
  Row _ := Nat → Fin (n+1)
  input row slot := match slot with
    | .inl impossible => impossible.elim
    | .inr position => row position
  output _ := (0 : Fin (n+1))


/-- At every stage all actual admissible countable operand families
    have rows. Their output is the least element. -/
theorem full_at (n : Nat) : FullTarget (rowsAt n) (domains.templates finitePoints) where
  functional _ _ _ := rfl
  eligible input _ := ⟨fun i => input (.inr i), fun
    | .inl impossible => impossible.elim
    | .inr _ => rfl⟩
  reverse {op} _ guard := (noGuards op guard).elim

def strictAdvance {n k : Nat} (le : n ≤ k) :
    DemandInterpretation.Map (rowsAt n) (rowsAt k) (finitePoints.advance le) where
  row source i := (source i).castLE (Nat.succ_le_succ le)
  input _ slot := by
    rcases slot with impossible | i
    · exact impossible.elim
    · rfl
  output _ := rfl

private def operation : signature.Operation := ⟨(), PUnit.unit⟩

private def diagonal : (signature.head operation).inputs.scope.Env finitePoints.colimit
  | .inl impossible => impossible.elim
  | .inr i => ((finitePoints.inclusion i).component ()).apply (⟨i, Nat.lt_succ_self i⟩ : Fin (i+1))

/-- No row interpretation on the actual pointwise carrier colimit
    whose rows come from individual stages can be full. This applies
    in particular when its rows are obtained by taking their directed
    union or by quotienting stage representatives. -/
theorem no_full_stage_representable_rows
    (rows : DemandInterpretation (signature.profile finitePoints) finitePoints.colimit)
    (represented : ∀ row : rows.Row operation, ∃ n, ∃ earlier : (rowsAt n).Row operation,
      ∀ slot, rows.input row slot = ((finitePoints.inclusion n).component ()).apply ((rowsAt n).input earlier slot)) :
    ¬ FullTarget rows (domains.templates finitePoints) := by
  intro full
  obtain ⟨row, inputs⟩ := full.eligible (op := operation) diagonal (fun check => (noGuards operation check).elim)
  obtain ⟨n, earlier, source⟩ := represented row
  let position := Sum.inr (α := PEmpty) (n+1)
  have equal := (source position).symm.trans (inputs position)
  have values := congrArg ((numbered.factor.component ()).apply) equal
  change (earlier (n+1)).val = n+1 at values
  exact (Nat.ne_of_lt ((earlier (n+1)).isLt)) values

end InfinitaryObstruction

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrintedRawCompiler.PrintedDependentChains.PrintedPrefixLimits.PrintedUnionColimit
