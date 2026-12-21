import CubicalSignatureOperationalRowClosure

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.OperationalReplayCores

open Signature LedgerIteration ConstructorCharts ScheduledTarget
open RawPrefixRecovery.Models (Rows Full)
open OperationalPathModels (Program Derives OutputComplete records)
open OperationalInitiality (Agrees)
open OperationalRowClosure (RowKey Replayed)
open RecursivePathModels (Claim)
open RoofNerves (RowSeparated)

universe m

section Cores

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {sig : Signature J} (written : Presentation sig) (program : Program sig C)
  {X Y : Diagram.{m,m,m} J} (original : Rows (C := C) sig X)

set_option hygiene false in
local notation "P" => sig.profile C
set_option hygiene false in
local notation "Tests" => written.domains.templates C

/-- The replay core retains the actual old witness, its input and
    its output, together with the two operational derivations. -/
abbrev core := OperationalRowClosure.restricted original (Replayed written program original)

def forget :
    DemandInterpretation.Map (core written program original) original (CoverModels.identity X) :=
  OperationalRowClosure.forget original (Replayed written program original)

/-- Original strict row maps restrict to replay cores. Both
    endpoints of each transported proof are fixed by the actual
    input and output equations of that row map. -/
def restrictMap {target : Rows (C := C) sig Y} {f : DiagramMap X Y}
    (map : DemandInterpretation.Map original target f) :
    DemandInterpretation.Map (core written program original) (core written program target) f where
  row {op} row := by
    let next := map.row row.val
    have sameInputs : (fun slot => target.input next slot) =
        (DemandScope.Env.map f (fun slot => original.input row.val slot)) :=
      funext (map.input row.val)
    have supplied := OperationalPathModels.derives_natural written program f row.property.1
    have calculated := OperationalPathModels.derives_natural written program f row.property.2
    refine ⟨next,?_⟩
    change Derives written program Y (.admitted op (fun slot => target.input next slot)) ∧
      Derives written program Y (.evaluation (fun slot => target.input next slot) (program.body op) (target.output next))
    exact ⟨sameInputs.symm ▸ supplied,(map.output row.val).symm ▸ (sameInputs.symm ▸ calculated)⟩
  input row slot := by exact map.input row.val slot
  output row := by exact map.output row.val

/-- The two geometric tuples at a replayed row are exactly those
    in its generated interpretation. -/
def toGenerated :
    DemandInterpretation.Map (core written program original) (records written program X) (CoverModels.identity X) where
  row row := ⟨fun slot => original.input row.val slot,original.output row.val,row.property.1,row.property.2⟩
  input _ _ := rfl
  output _ := rfl

variable (full : FullTarget original (Tests)) (agreement : Agrees program original)

set_option hygiene false in
local notation "ReadOld" => OperationalInitiality.interpretRows written program original full agreement (CoverModels.identity X)

/-- The original interpretation of a generated row belongs to the
    core, with its already verified recursive body and guard
    proofs at the exact chosen old witness. -/
noncomputable def fromGenerated :
    DemandInterpretation.Map (records written program X) (core written program original) (CoverModels.identity X) where
  row {op} row := by
    let old := (ReadOld).row row
    have sameInputs : (fun slot => original.input old slot) = row.input :=
      funext ((ReadOld).input row)
    have sameOutput : original.output old = row.output := (ReadOld).output row
    refine ⟨old,?_⟩
    change Derives written program X (.admitted op (fun slot => original.input old slot)) ∧
      Derives written program X (.evaluation (fun slot => original.input old slot) (program.body op) (original.output old))
    exact ⟨sameInputs.symm ▸ row.admitted,sameOutput.symm ▸ (sameInputs.symm ▸ row.calculated)⟩
  input row slot := by exact (ReadOld).input row slot
  output row := by exact (ReadOld).output row

theorem to_from {op : sig.Operation} (row : (records written program X).Row op) :
    (toGenerated written program original).row ((fromGenerated written program original full agreement).row row) = row := by
  apply OperationalInitiality.generated_rowSeparated written program
  exact (ReadOld).input row

theorem from_to (separated : RoofNerves.RowSeparated original) {op : sig.Operation}
    (row : (core written program original).Row op) :
    (fromGenerated written program original full agreement).row ((toGenerated written program original).row row) = row := by
  apply Subtype.ext
  apply separated
  exact (ReadOld).input ((toGenerated written program original).row row)

include full agreement in
theorem core_agrees : Agrees program (core written program original) := by
  intro op row
  have reading := (OperationalPathModels.evaluation_iff written program (fun slot => original.input row.val slot)
    (program.body op) (original.output row.val)).mp row.property.2
  exact reading.map (fromGenerated written program original full agreement)

include full agreement in
/-- Even when the old model has additional witnesses in cyclic
    parts of its guards, the replay core is full precisely when
    the operational bodies compute on admitted inputs. -/
theorem core_full_domains_iff :
    FullTarget (core written program original) (Tests) ↔ OutputComplete written program X := by
  constructor
  · intro actual op input allowed
    have guards : ∀ check, ((Tests).test op check).Holds (records written program X) input :=
      OperationalPathModels.sound written program allowed
    obtain ⟨row,reads⟩ := actual.eligible input (fun check =>
      DemandTest.holds_map (fromGenerated written program original full agreement) (guards check))
    exact ⟨original.output row.val,(funext reads) ▸ row.property.2⟩
  · intro complete
    have generated := (OperationalPathModels.full_domains_iff written program).mpr complete
    refine ⟨?_,?_,?_⟩
    · intro op first next inputs
      exact full.functional first.val next.val inputs
    · intro op input guards
      obtain ⟨row,reads⟩ := generated.eligible input (fun check => DemandTest.holds_map
        (toGenerated written program original) (guards check))
      refine ⟨(fromGenerated written program original full agreement).row row,fun slot => ?_⟩
      exact ((fromGenerated written program original full agreement).input row slot).trans (reads slot)
    · intro op row guard
      exact ((OperationalRowClosure.replayed_fixed_point written program original full agreement ⟨op,row.val⟩).mp
        row.property).1 guard

include full agreement in
/-- The full original model's licensed laws still hold in its
    replay core. Define each written right side there by the
    original license, then compare its value in the old model. -/
theorem core_full (typed : ConsequentLaws.Typed (C := C) written)
    (complete : OutputComplete written program X) (oldLaws : written.RowsCompute original) :
    Full written (core written program original) := by
  let target := core written program original
  have certified : FullTarget target (Tests) := (core_full_domains_iff written program original full agreement).mpr complete
  refine ⟨certified,?_⟩
  intro i d law
  dsimp only
  intro row
  let input := fun slot => target.input row slot
  obtain ⟨observed,read⟩ := ConsequentLaws.right_defined written target certified typed law input (certified.reverse row)
  have old := oldLaws law row.val
  have exactResult := TargetEvaluation.unique original (fun slot => original.input row.val slot)
    full.functional ((written.equation law).result.lower C)
    (read.map (forget written program original)) old
  exact exactResult ▸ read


-- Once selected, a row's certificate is independent of which
-- ambient witness set supplies its underlying tuple.
theorem every_core_row_replays (key : RowKey (core written program original)) :
    Replayed written program (core written program original) key :=
  key.2.property

include full agreement in
theorem generated_full_from_core (typed : ConsequentLaws.Typed (C := C) written)
    (complete : OutputComplete written program X) (oldLaws : written.RowsCompute original) :
    Full written (records written program X) :=
  OperationalRowClosure.full_of_all_replayed written program (core written program original)
    (core_agrees written program original full agreement) (every_core_row_replays written program original)
    (core_full written program original full agreement typed complete oldLaws)

end Cores

section Retracts

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {sig : Signature J} (written : Presentation sig) (program : Program sig C)
  {X Y : Diagram.{m,m,m} J} (into : DiagramMap X Y) (back : DiagramMap Y X)

/-- All admitted-body computations descend along a carrier
    retraction. The larger diagram need not yet have a chosen
    full algebra model. -/
theorem complete_of_retract (split : composeMap into back = CoverModels.identity X)
    (complete : OutputComplete written program Y) : OutputComplete written program X := by
  intro op input legal
  have transported := OperationalPathModels.derives_natural written program into legal
  obtain ⟨output,read⟩ := complete op (input.map into) transported
  have returned := OperationalPathModels.derives_natural written program back read
  have exactInputs : (input.map into).map back = input := funext fun slot =>
    congrArg (fun map : DiagramMap X X => (map.component _).apply (input slot)) split
  refine ⟨(back.component _).apply output,?_⟩
  change Derives written program X (.evaluation ((input.map into).map back) (program.body op)
      ((back.component _).apply output)) at returned
  exact exactInputs ▸ returned

end Retracts

section PrintedModels

open DeclarativeRaw.Named (Names)
open RoofLocalization (Model Strict Inverse)
open BrownMappingPaths (pathDiagram CheckedPathRows)
open GuardedRoofComposition (Denominator)

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token Root Label : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  {table : Table SortLabel VarLabel Token Root Label} {header : Table.Checked sorts table}
  {body : Body (J := J) table} {I : Type m} {parts : I → Prefix (C := C) header body}
  (covers : Cover header body parts)

set_option hygiene false in
local notation "Models" => Model covers sortEq
set_option hygiene false in
local notation "Written" => (stage (sortEq := sortEq) covers).written
set_option hygiene false in
local notation "Cat" => RoofLocalization.strictCategory covers sortEq
set_option hygiene false in
local infixl:70 " ≫ₘ " => (Cat).thenDo

variable (program : Program header.signature C) (typed : ConsequentLaws.Typed (C := C) (Written))
  (original : Models) (agreement : Agrees program original.rows)
  (complete : OutputComplete (Written) program original.carrier)

noncomputable def coreModel : Models :=
  ⟨original.carrier,core (Written) program original.rows,
    core_full (Written) program original.rows original.full.1 agreement typed complete original.full.2⟩

noncomputable def generatedModel : Models :=
  ⟨original.carrier,records (Written) program original.carrier,
    generated_full_from_core (Written) program original.rows original.full.1 agreement typed complete original.full.2⟩

noncomputable def coreInclusion : (Cat).Hom (coreModel covers program typed original agreement complete) original :=
  ⟨CoverModels.identity original.carrier,forget (Written) program original.rows⟩

noncomputable def coreRead :
    (Cat).Hom (coreModel covers program typed original agreement complete)
      (generatedModel covers program typed original agreement complete) :=
  ⟨CoverModels.identity original.carrier,toGenerated (Written) program original.rows⟩

noncomputable def coreRestore :
    (Cat).Hom (generatedModel covers program typed original agreement complete)
      (coreModel covers program typed original agreement complete) :=
  ⟨CoverModels.identity original.carrier,fromGenerated (Written) program original.rows original.full.1 agreement⟩

theorem core_split :
    coreRestore covers program typed original agreement complete ≫ₘ coreRead covers program typed original agreement complete =
      (Cat).id (generatedModel covers program typed original agreement complete) :=
  Strict.ext covers rfl (fun _ row => to_from (Written) program original.rows original.full.1 agreement row)

theorem core_read_denominator : Denominator covers (coreRead covers program typed original agreement complete) :=
  ⟨⟨BrownDenominators.UniformLeg.identity original.carrier Cofibrations.original⟩,
    Denominator.rows_of_split covers (coreRestore covers program typed original agreement complete)
      (core_split covers program typed original agreement complete)⟩

noncomputable def coreInverse (separated : RowSeparated original.rows) :
    Inverse (coreRead covers program typed original agreement complete) where
  inv := coreRestore covers program typed original agreement complete
  forward_inv := Strict.ext covers rfl (fun _ row => from_to (Written) program original.rows original.full.1 agreement separated row)
  inv_forward := core_split covers program typed original agreement complete

variable (oldPaths : CheckedPathRows covers original)
  (pathAgreement : Agrees program oldPaths.rows)
  (pathComplete : OutputComplete (Written) program (pathDiagram original.carrier))

/-- Restrict the old full path model to its replay core. Its
    endpoint and constant maps are literally the original strict
    maps on retained witnesses, even when they repeat. -/
noncomputable def checkedCorePaths : CheckedPathRows covers (coreModel covers program typed original agreement complete) where
  rows := core (Written) program oldPaths.rows
  full := core_full (Written) program oldPaths.rows oldPaths.full.1 pathAgreement typed pathComplete oldPaths.full.2
  atEnd side := restrictMap (Written) program oldPaths.rows (oldPaths.atEnd side)
  reflexive := restrictMap (Written) program original.rows oldPaths.reflexive
  constantEnds side op row := Subtype.ext (oldPaths.constantEnds side op row.val)

end PrintedModels

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.OperationalReplayCores

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.OperationalReplayCores.CyclicGuard

open BoundSides (CubeSub)
open Signature LedgerIteration ConstructorCharts ScheduledTarget
open RawPrefixRecovery.Models (Rows Full)
open OperationalPathModels (Program Derives OutputComplete records)
open OperationalInitiality (Agrees)
open OperationalRowClosure (Replayed RowKey)
open OperationalReplayCores
open RecursivePathModels (Claim)

private def sort : SortCategory.{0,0} where
  Obj := Unit
  Hom _ _ := Unit
  id _ := ()
  thenDo _ _ := ()
  id_then _ := rfl
  then_id _ := rfl
  assoc _ _ _ := rfl

private def unit : Presheaf.{0} :=
  ⟨fun _ => Unit,fun v _ => v,fun _ => rfl,fun _ _ _ => rfl,fun {_ _} _ {_ _} _ => rfl⟩

private def diagram : Diagram.{0,0,0} sort where
  carrier _ := unit
  arrow _ := Map.identityMap unit
  identity _ := rfl
  compose _ _ _ := rfl

private def chain : DiagramChain.{0,0,0,0} DirectedStages.natural sort where
  stage _ := diagram
  advance _ := CoverModels.identity _
  identity _ := rfl
  compose _ _ _ := rfl

private abbrev earlier : Arity sort := (.empty : Arity sort).small () 0
private abbrev arguments : Arity sort := earlier.small () 0

private def signature : Signature sort where
  Constructor := Unit
  declare _ := .decoded ⟨arguments,(),0⟩

private def op : signature.Operation := ⟨(),PUnit.unit⟩

private theorem only (name : signature.Operation) : name = op := by
  rcases name with ⟨root,branch⟩
  cases root
  cases branch
  rfl

private def previousName : earlier.scope.Variable := .inr PUnit.unit
private def codeArgs : ∀ slot : (signature.head op).inputs.scope.Variable,
    Code signature earlier.scope ((signature.head op).inputs.scope.sort slot) ((signature.head op).inputs.scope.cube slot) := by
  rintro ((no | first) | next)
  · exact no.elim
  · cases first
    exact .var previousName
  · cases next
    exact .var previousName

-- The only guard for the second input contains a call to the same
-- operation on the first input supplied in both argument places.
private def domains : Signature.Domains signature where
  context chosen := by
    cases only chosen
    exact .extend (.extend .empty (fun _ => none)) (fun _ =>
      some ⟨(),0,(),CubeSub.identity,.apply op codeArgs⟩)

private def written : Presentation signature where
  domains := domains
  IndexLaw _ _ := PEmpty
  indexEquation name := name.elim
  Identity := PEmpty
  cell := PEmpty.elim
  dimension := PEmpty.elim
  identity name := name.elim

private def firstSlot : ((signature.profile chain).scopeOf op).Variable := .inl (.inr PUnit.unit)

private def program : Program signature chain where
  body chosen := by
    cases only chosen
    exact .var firstSlot

private def old : Rows (C := chain) signature diagram where
  Row _ := Unit
  input _ _ := ()
  output _ := ()

private theorem everyTermReads {scope : DemandScope.{0,0,0} sort} (input : scope.Env diagram)
    {i d} (term : DemandTerm (signature.profile chain) scope i d) : DemandTerm.Eval old input term () := by
  induction term with
  | var name =>
    exact (Subsingleton.elim (α := Unit) (input name) ()) ▸ (DemandTerm.Eval.var name)
  | restrict move _ read => exact .restrict move read
  | project move _ read => exact .project move read
  | call op arguments each => exact DemandTerm.Eval.call (records := old) (env := input) arguments () each

private theorem old_full : Full written old := by
  refine ⟨⟨fun _ _ _ => rfl,fun _ _ => ⟨(),fun _ => Subsingleton.elim (α := Unit) _ _⟩,?_⟩,?_⟩
  · intro op row guard
    change DemandTest.Holds old (fun slot => old.input row slot) (((written.domains.templates chain).test op guard))
    generalize (written.domains.templates chain).test op guard = test
    cases test with
    | defined term => exact ⟨(),everyTermReads _ term⟩
    | equal first next => exact ⟨(),everyTermReads _ first,everyTermReads _ next⟩
  · intro i d law
    cases law with
    | index a => exact a.elim
    | endpoint a _ => exact a.elim

private theorem agrees : Agrees program old := fun _row => everyTermReads _ _

private theorem complete : OutputComplete written program diagram :=
  OperationalPathModels.complete_of_witnesses written program (by
    intro chosen
    cases only chosen
    exact .geometric True.intro)

private theorem typed : ConsequentLaws.Typed (C := chain) written := by
  intro i d law
  cases law with
  | index a => exact a.elim
  | endpoint a _ => exact a.elim

private def rootCall {scope : DemandScope.{0,0,0} sort} {i d} (term : DemandTerm (signature.profile chain) scope i d) : Bool :=
  match term with
  | .call _ _ => true
  | _ => false

private def testsCall {scope : DemandScope.{0,0,0} sort} (test : DemandTest (signature.profile chain) scope) : Bool :=
  match test with
  | .defined term => rootCall term
  | .equal first next => rootCall first || rootCall next

private def Safe : Claim signature chain diagram → Prop
  | .admitted _ _ => False
  | .evaluation _ term _ => rootCall term = false
  | .guard _ test => testsCall test = false

private theorem no_call_derives {claim : Claim signature chain diagram} (proof : Derives written program diagram claim) :
    Safe claim := by
  induction proof with
  | @admit chosen input checks lower =>
    cases only chosen
    let test : (written.domains.templates chain).Index op := .inr ⟨PUnit.unit,rfl⟩
    have impossible := lower test
    have reads : testsCall ((written.domains.templates chain).test op test) = true := rfl
    exact Bool.noConfusion (reads.symm.trans impossible)
  | var _ _ | restrict _ _ _ | project _ _ _ => rfl
  | call _ _ _ _ _ _ admitted _ => exact admitted.elim
  | defined _ reading => exact reading
  | equal _ _ lower upper =>
    change (_ || _) = false
    rw [show _ = false from lower,show _ = false from upper]
    rfl

theorem old_has_a_nonreplayed_row : ¬ Replayed written program old (⟨op,()⟩ : RowKey old) :=
  fun replay => no_call_derives replay.1

theorem empty_core_is_full :
    Full written (core written program old) ∧ Nonempty (old.Row op) ∧
      ¬ Nonempty ((core written program old).Row op) :=
  ⟨core_full written program old old_full.1 agrees typed complete old_full.2,
    ⟨()⟩,fun ⟨row⟩ => old_has_a_nonreplayed_row (by cases row.val; exact row.property)⟩

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.OperationalReplayCores.CyclicGuard
