import CubicalSignatureOperationalPathModels

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.OperationalPullbacks

open BoundSides (CubeSub)
open Signature LedgerIteration ConstructorCharts ScheduledTarget
open OperationalPathModels (Program Derives OutputComplete Laws Row records derives_natural)
open RecursivePathModels (Claim)
open RawPrefixRecovery.Models (Rows Full)

universe m

section Derivations

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {sig : Signature J} (written : Presentation sig) (program : Program sig C)

set_option hygiene false in
local notation "P" => sig.profile C
set_option hygiene false in
local notation "Tests" => written.domains.templates C

variable {X Y Z : Diagram.{m,m,m} J} (f : DiagramMap X Z) (g : DiagramMap Y Z)

set_option hygiene false in
local notation "L" => DiagramPullback.diagram f g
set_option hygiene false in
local notation "Left" => DiagramPullback.left f g
set_option hygiene false in
local notation "Right" => DiagramPullback.right f g

private def inspectEval {X : Diagram.{m,m,m} J} {scope : DemandScope.{m,m,m} J} (input : scope.Env X) :
    ∀ {i d}, DemandTerm (P) scope i d → (X.carrier i).At d → Prop
  | _, _, .var name, out => input name = out
  | _, _, .restrict sub child, out =>
    ∃ earlier, Derives written program X (.evaluation input child earlier) ∧ (X.carrier _).restrict earlier sub = out
  | _, _, .project move child, out =>
    ∃ earlier, Derives written program X (.evaluation input child earlier) ∧ (X.arrow move).apply earlier = out
  | _, _, .call op arguments, out =>
    ∃ operands : ((P).scopeOf op).Env X,
      (∀ slot, Derives written program X (.evaluation input (arguments slot) (operands slot))) ∧
      Derives written program X (.admitted op operands) ∧
      Derives written program X (.evaluation operands (program.body op) out)

private def inspection {X : Diagram.{m,m,m} J} : Claim sig C X → Prop
  | .admitted op input => ∀ guard, Derives written program X (.guard input ((Tests).test op guard))
  | .evaluation input term out => inspectEval written program input term out
  | .guard input (.defined term) => ∃ out, Derives written program X (.evaluation input term out)
  | .guard input (.equal first next) => ∃ out,
      Derives written program X (.evaluation input first out) ∧ Derives written program X (.evaluation input next out)

private theorem inspect {X : Diagram.{m,m,m} J} {claim : Claim sig C X}
    (proof : Derives written program X claim) : inspection written program claim := by
  cases proof with
  | admit checks => exact checks
  | var _ _ => rfl
  | restrict _ reading => exact ⟨_,reading,rfl⟩
  | project _ reading => exact ⟨_,reading,rfl⟩
  | call _ operands reads admitted calculated => exact ⟨operands,reads,admitted,calculated⟩
  | defined reading => exact ⟨_,reading⟩
  | equal lower upper => exact ⟨_,lower,upper⟩

private def CanPair : Claim sig C X → Prop
  | .admitted op inputs => ∀ paired : ((P).scopeOf op).Env L, paired.map Left = inputs →
      Derives written program Y (.admitted op (paired.map Right)) →
      Derives written program L (.admitted op paired)
  | .evaluation (i := i) (d := d) inputs term left => ∀ paired : DemandScope.Env _ L, paired.map Left = inputs →
      ∀ right : (Y.carrier i).At d, Derives written program Y (.evaluation (paired.map Right) term right) →
      ∃ compatible : (g.component i).apply right = (f.component i).apply left,
        Derives written program L (.evaluation paired term (⟨(left,right),compatible⟩ : ((L).carrier i).At d))
  | .guard inputs test => ∀ paired : DemandScope.Env _ L, paired.map Left = inputs →
      Derives written program Y (.guard (paired.map Right) test) →
      Derives written program L (.guard paired test)

/-- Pair actual recursive proof trees over the carrier pullback.
The recursive call branch pairs its whole guard proof and its
calculated body on the very same compatible operands. -/
private theorem can_pair {claim : Claim sig C X} (proof : Derives written program X claim) :
    CanPair written program f g claim := by
  induction proof with
  | admit _ prior =>
    intro paired inputs proof
    apply Derives.admit
    intro guard
    exact prior guard paired inputs (inspect written program proof guard)
  | var input name =>
    intro paired inputs out proof
    have sameRight := inspect written program proof
    have sameLeft := congrFun inputs name
    change ((paired name).val.2 : (Y.carrier _).At _) = out at sameRight
    change ((paired name).val.1 : (X.carrier _).At _) = input name at sameLeft
    have compatible := (congrArg (g.component _).apply sameRight).symm.trans
      ((paired name).property.trans (congrArg (f.component _).apply sameLeft))
    have samePair : paired name = ⟨(input name,out),compatible⟩ := Subtype.ext (Prod.ext sameLeft sameRight)
    exact ⟨compatible, samePair ▸ Derives.var paired name⟩
  | restrict sub _ prior =>
    intro paired inputs out proof
    obtain ⟨earlier,read,rfl⟩ := inspect written program proof
    obtain ⟨compatible,joined⟩ := prior paired inputs earlier read
    exact ⟨_, .restrict sub joined⟩
  | project move _ prior =>
    intro paired inputs out proof
    obtain ⟨earlier,read,rfl⟩ := inspect written program proof
    obtain ⟨compatible,joined⟩ := prior paired inputs earlier read
    exact ⟨_, .project move joined⟩
  | call arguments operands _ _ _ slotProof guardProof bodyProof =>
    intro paired inputs out proof
    obtain ⟨other,reads,allowed,calculated⟩ := inspect written program proof
    let found := fun slot => slotProof slot paired inputs (other slot) (reads slot)
    let actual : DemandScope.Env _ L := fun slot => ⟨(operands slot,other slot), (found slot).elim (fun agrees _ => agrees)⟩
    have admitted := guardProof actual rfl allowed
    obtain ⟨compatible, computes⟩ := bodyProof actual rfl out calculated
    exact ⟨compatible, .call arguments actual (fun slot => (found slot).elim (fun _ reading => reading)) admitted computes⟩
  | defined _ prior =>
    intro paired inputs proof
    obtain ⟨out,read⟩ := inspect written program proof
    obtain ⟨compatible,joined⟩ := prior paired inputs out read
    exact .defined joined
  | equal _ _ left right =>
    intro paired inputs proof
    obtain ⟨out,low,high⟩ := inspect written program proof
    obtain ⟨compatible,pairedLow⟩ := left paired inputs out low
    obtain ⟨compatible',pairedHigh⟩ := right paired inputs out high
    exact .equal pairedLow pairedHigh

theorem pair_evaluation {scope : DemandScope.{m,m,m} J} (inputs : scope.Env L) {i d}
    (term : DemandTerm (P) scope i d) (first : (X.carrier i).At d) (next : (Y.carrier i).At d)
    (lower : Derives written program X (.evaluation (inputs.map Left) term first))
    (upper : Derives written program Y (.evaluation (inputs.map Right) term next)) :
    ∃ compatible : (g.component i).apply next = (f.component i).apply first,
      Derives written program L (.evaluation inputs term (⟨(first,next),compatible⟩ : ((L).carrier i).At d)) :=
  can_pair written program f g lower inputs rfl next upper

theorem pair_guard {scope : DemandScope.{m,m,m} J} (inputs : scope.Env L) (test : DemandTest (P) scope)
    (lower : Derives written program X (.guard (inputs.map Left) test))
    (upper : Derives written program Y (.guard (inputs.map Right) test)) :
    Derives written program L (.guard inputs test) :=
  can_pair written program f g lower inputs rfl upper

theorem pair_admitted (op : sig.Operation) (inputs : ((P).scopeOf op).Env L)
    (lower : Derives written program X (.admitted op (inputs.map Left)))
    (upper : Derives written program Y (.admitted op (inputs.map Right))) :
    Derives written program L (.admitted op inputs) :=
  can_pair written program f g lower inputs rfl upper

/-- Actual output totality is preserved by the carrier pullback,
without replacing the recursive bodies by structural selectors. -/
theorem pullback_complete (lower : OutputComplete written program X) (upper : OutputComplete written program Y) :
    OutputComplete written program L := by
  intro op input allowed
  obtain ⟨left,one⟩ := lower op (input.map Left) (derives_natural written program Left allowed)
  obtain ⟨right,two⟩ := upper op (input.map Right) (derives_natural written program Right allowed)
  obtain ⟨compatible,calculated⟩ := pair_evaluation written program f g input (program.body op) left right one two
  exact ⟨⟨(left,right),compatible⟩, calculated⟩

private theorem functional (carrier : Diagram.{m,m,m} J) :
    TargetEvaluation.Functional (records written program carrier) := by
  intro op first next same
  have equal : first.input = next.input := funext same
  exact OperationalPathModels.evaluation_unique written program first.calculated (equal.symm ▸ next.calculated)

abbrev pairedRecords : Rows (C := C) sig L :=
  DemandInterpretation.Pullback.records (OperationalPathModels.rowMap written program f)
    (OperationalPathModels.rowMap written program g) (functional written program Z)

private def mergeRow {op : sig.Operation} (pair : (pairedRecords written program f g).Row op) :
    (records written program L).Row op where
  input := fun slot => (pairedRecords written program f g).input pair slot
  output := (pairedRecords written program f g).output pair
  admitted := pair_admitted written program f g op _ pair.left.admitted pair.right.admitted
  calculated := by
    obtain ⟨agrees,computed⟩ := pair_evaluation written program f g (fun slot => (pairedRecords written program f g).input pair slot) (program.body op)
      pair.left.output pair.right.output pair.left.calculated pair.right.calculated
    exact computed

private def splitRow {op : sig.Operation} (row : (records written program L).Row op) :
    (pairedRecords written program f g).Row op :=
  ⟨(OperationalPathModels.rowMap written program Left).row row,
    (OperationalPathModels.rowMap written program Right).row row, fun slot => (row.input slot).property.symm⟩

/-- Merge real paired rows into the original recursive interpreter on
the pullback carrier. Both row values are preserved literally. -/
def mergeRows : DemandInterpretation.Map (pairedRecords written program f g) (records written program L)
    (CoverModels.identity L) :=
  ⟨mergeRow written program f g, fun _ _ => rfl, fun _ => rfl⟩

def splitRows : DemandInterpretation.Map (records written program L) (pairedRecords written program f g)
    (CoverModels.identity L) :=
  ⟨splitRow written program f g, fun _ _ => rfl, fun _ => rfl⟩

theorem merge_split {op : sig.Operation} (row : (records written program L).Row op) :
    (mergeRows written program f g).row ((splitRows written program f g).row row) = row :=
  OperationalPathModels.Row.ext written program rfl rfl

theorem split_merge {op : sig.Operation} (row : (pairedRecords written program f g).Row op) :
    (splitRows written program f g).row ((mergeRows written program f g).row row) = row := by
  cases row
  rfl

end Derivations

section PathDiagrams

open BrownMappingPaths (pathDiagram applyPaths endpointDiagram constantDiagram)

variable {J : SortCategory.{m,m}} {X Y Z : Diagram.{m,m,m} J}

def pathMap (map : DiagramMap X Y) : DiagramMap (pathDiagram X) (pathDiagram Y) :=
  ⟨fun sort => applyPaths (map.component sort), map.commutes⟩

theorem pathMap_id : pathMap (CoverModels.identity X) = CoverModels.identity (pathDiagram X) := rfl

theorem pathMap_comp (f : DiagramMap X Y) (g : DiagramMap Y Z) :
    pathMap (composeMap f g) = composeMap (pathMap f) (pathMap g) :=
  rfl

theorem pathMap_endpoint (map : DiagramMap X Y) (side : Bool) :
    composeMap (pathMap map) (endpointDiagram Y side) = composeMap (endpointDiagram X side) map :=
  DiagramMap.ext_components fun sort _ cube => (map.component sort).natural cube (CubeSub.close side)

theorem pathMap_constant (map : DiagramMap X Y) :
    composeMap (constantDiagram X) (pathMap map) = composeMap map (constantDiagram Y) :=
  DiagramMap.ext_components fun sort _ cube => ((map.component sort).natural cube CubeSub.weaken).symm

/-- Adding the path coordinate keeps exactly the same pairs and
compatibility equations of the original carrier pullback. -/
theorem pathDiagram_pullback (f : DiagramMap X Z) (g : DiagramMap Y Z) :
    pathDiagram (DiagramPullback.diagram f g) = DiagramPullback.diagram (pathMap f) (pathMap g) :=
  rfl

end PathDiagrams

section ActualModels

open DeclarativeRaw.Named (Names)
open RoofLocalization (Model Strict Functor Transformation Inverse)
open BrownMappingPaths (pathDiagram endpointDiagram constantDiagram)
open RoofNerves

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token Root Label : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  {table : Table SortLabel VarLabel Token Root Label} {header : Table.Checked sorts table}
  {body : Body (J := J) table} {I : Type m} {parts : I → Prefix (C := C) header body}
  (covers : Cover header body parts)

set_option hygiene false in
local notation "Written" => (stage (sortEq := sortEq) covers).written
set_option hygiene false in
local notation "ModelCat" => RoofLocalization.strictCategory covers sortEq

variable (program : Program header.signature C) (laws : Laws (Written) program)

/- Totality on all diagrams is supplied by any checked operational
totality criterion, including the ranked recursive-call theorem. -/
variable (complete : ∀ carrier : Diagram.{m,m,m} J, OutputComplete (Written) program carrier)

def diagrams (J : SortCategory.{m,m}) : SortCategory.{m+1,m} where
  Obj := Diagram.{m,m,m} J
  Hom := DiagramMap
  id := CoverModels.identity
  thenDo := composeMap
  id_then _ := rfl
  then_id _ := rfl
  assoc _ _ _ := rfl

noncomputable def generated (carrier : Diagram.{m,m,m} J) : Model covers sortEq :=
  OperationalPathModels.model covers program laws carrier
    (complete carrier)

private theorem generated_separated (carrier : Diagram.{m,m,m} J) :
    RowSeparated (generated covers program laws complete carrier).rows := by
  intro op first next same
  have inputs : first.input = next.input := funext same
  exact OperationalPathModels.Row.ext (Written) program inputs
    (OperationalPathModels.evaluation_unique (Written) program first.calculated (inputs.symm ▸ next.calculated))

noncomputable def generatedMap {X Y : Diagram.{m,m,m} J} (arrow : DiagramMap X Y) :
    Strict covers (generated covers program laws complete X) (generated covers program laws complete Y) :=
  OperationalPathModels.map covers program laws arrow

/-- Strict maps of generated operational models are determined by
their actual geometric carrier maps. -/
theorem generated_ext {X Y : Diagram.{m,m,m} J}
    {first next : Strict covers (generated covers program laws complete X) (generated covers program laws complete Y)}
    (same : first.carrier = next.carrier) : first = next :=
  ComponentRoofNerves.strict_eq_of_carrier covers (generated_separated covers program laws complete Y) same

noncomputable def generatedCategory : SortCategory.{m+1,m} where
  Obj := Diagram.{m,m,m} J
  Hom first next := Strict covers (generated covers program laws complete first) (generated covers program laws complete next)
  id model := (ModelCat).id (generated covers program laws complete model)
  thenDo first next := (ModelCat).thenDo first next
  id_then first := (ModelCat).id_then first
  then_id first := (ModelCat).then_id first
  assoc first next last := (ModelCat).assoc first next last

set_option hygiene false in
local notation "GeneratedCat" => generatedCategory covers program laws complete

noncomputable def readStrict : Functor GeneratedCat (diagrams J) where
  obj := id
  map arrow := arrow.carrier
  map_id _ := rfl
  map_comp _ _ := rfl

noncomputable def writeStrict : Functor (diagrams J) GeneratedCat where
  obj := id
  map arrow := generatedMap covers program laws complete arrow
  map_id _ := generated_ext covers program laws complete rfl
  map_comp _ _ := generated_ext covers program laws complete rfl

theorem write_read :
    (writeStrict covers program laws complete).comp (readStrict covers program laws complete) =
      Nerve.identity (diagrams J) := rfl

theorem read_write :
    (readStrict covers program laws complete).comp (writeStrict covers program laws complete) =
      Nerve.identity GeneratedCat := by
  apply Functor.ext (first := (readStrict covers program laws complete).comp (writeStrict covers program laws complete))
    (next := Nerve.identity GeneratedCat) rfl
  apply heq_of_eq
  funext _ _ arrow
  exact generated_ext covers program laws complete rfl

/-- Every compatible finite ordinal chart of strict operational models
can be read and reconstructed with its entire row map in every degree. -/
theorem reconstructSimplex {d : Nat} (simplex : Nerve.Simplex GeneratedCat d) :
    Nerve.map (writeStrict covers program laws complete) (Nerve.map (readStrict covers program laws complete) simplex) = simplex := by
  refine Functor.ext
    (first := Nerve.map (writeStrict covers program laws complete) (Nerve.map (readStrict covers program laws complete) simplex))
    (next := simplex) rfl ?_
  apply heq_of_eq
  funext _ _ arrow
  exact generated_ext covers program laws complete rfl

noncomputable def pathFunctor : Functor GeneratedCat GeneratedCat where
  obj := pathDiagram
  map arrow := generatedMap covers program laws complete (pathMap arrow.carrier)
  map_id _ := generated_ext covers program laws complete rfl
  map_comp _ _ := generated_ext covers program laws complete rfl

noncomputable def evalPath (side : Bool) : Transformation (pathFunctor covers program laws complete)
    (Nerve.identity GeneratedCat) where
  component X := generatedMap covers program laws complete (endpointDiagram X side)
  natural arrow := generated_ext covers program laws complete (pathMap_endpoint arrow.carrier side)

noncomputable def constantPath : Transformation (Nerve.identity GeneratedCat)
    (pathFunctor covers program laws complete) where
  component X := generatedMap covers program laws complete (constantDiagram X)
  natural arrow := generated_ext covers program laws complete (pathMap_constant arrow.carrier).symm

theorem eval_constant (X : Diagram.{m,m,m} J) (side : Bool) :
    (GeneratedCat).thenDo ((constantPath covers program laws complete).component X)
      ((evalPath covers program laws complete side).component X) = (GeneratedCat).id X :=
  generated_ext covers program laws complete (BrownMappingPaths.constant_endpointDiagram X side)

open ReflectedEndpointRoofs (mixedPullback projectLeft projectRight)

variable {X Y Z : Diagram.{m,m,m} J} (f : DiagramMap X Z) (g : DiagramMap Y Z)

private noncomputable abbrev pairedModel :=
  mixedPullback covers (generatedMap covers program laws complete f) (generatedMap covers program laws complete g)

private noncomputable abbrev directModel :=
  generated covers program laws complete (DiagramPullback.diagram f g)

noncomputable def toDirect : Strict covers (pairedModel covers program laws complete f g)
    (directModel covers program laws complete f g) :=
  ⟨CoverModels.identity _, mergeRows (Written) program f g⟩

noncomputable def fromDirect : Strict covers (directModel covers program laws complete f g)
    (pairedModel covers program laws complete f g) :=
  ⟨CoverModels.identity _, splitRows (Written) program f g⟩

/-- The comparison between the actual paired-row model and the same
operational program on the pullback carrier is a strict isomorphism. -/
noncomputable def pullbackInverse : Inverse (E := ModelCat) (toDirect covers program laws complete f g) :=
  ⟨fromDirect covers program laws complete f g,
    Strict.ext covers rfl (fun _ row => split_merge (Written) program f g row),
    Strict.ext covers rfl (fun _ row => merge_split (Written) program f g row)⟩

theorem toDirect_left :
    (ModelCat).thenDo (toDirect covers program laws complete f g)
      (generatedMap covers program laws complete (DiagramPullback.left f g)) =
    projectLeft covers (generatedMap covers program laws complete f) (generatedMap covers program laws complete g) :=
  ComponentRoofNerves.strict_eq_of_carrier covers (generated_separated covers program laws complete X) rfl

theorem toDirect_right :
    (ModelCat).thenDo (toDirect covers program laws complete f g)
      (generatedMap covers program laws complete (DiagramPullback.right f g)) =
    projectRight covers (generatedMap covers program laws complete f) (generatedMap covers program laws complete g) :=
  ComponentRoofNerves.strict_eq_of_carrier covers (generated_separated covers program laws complete Y) rfl

/-- Adding the path coordinate preserves the actual pullback rows,
up to the strict comparison that retains each witness and its value. -/
noncomputable def pathPullbackInverse :
    Inverse (E := ModelCat) (toDirect covers program laws complete (pathMap f) (pathMap g)) :=
  pullbackInverse covers program laws complete (pathMap f) (pathMap g)

section FixedBasePaths

open StructuralPathModels (relativeDiagram relativeEnd relativeBase relativeConstant fixedLowerUniform)
open GuardedRoofComposition (Denominator)

variable {Origin Base : Diagram.{m,m,m} J} (over : DiagramMap Origin Base)

noncomputable def relativeModel : Model covers sortEq :=
  generated covers program laws complete (relativeDiagram over)

noncomputable def relativeEndpoint (side : Bool) :
    Strict covers (relativeModel covers program laws complete over) (generated covers program laws complete Origin) :=
  generatedMap covers program laws complete (relativeEnd over side)

noncomputable def relativeUnit :
    Strict covers (generated covers program laws complete Origin) (relativeModel covers program laws complete over) :=
  generatedMap covers program laws complete (relativeConstant over)

theorem endpoint_over (side : Bool) :
    (ModelCat).thenDo (relativeEndpoint covers program laws complete over side)
      (generatedMap covers program laws complete over) =
    generatedMap covers program laws complete (relativeBase over) :=
  generated_ext covers program laws complete (StructuralPathModels.relativeEnd_over over side)

theorem unit_endpoint (side : Bool) :
    (ModelCat).thenDo (relativeUnit covers program laws complete over)
      (relativeEndpoint covers program laws complete over side) =
    (ModelCat).id (generated covers program laws complete Origin) :=
  generated_ext covers program laws complete (StructuralPathModels.relativeConstant_end over side)

/-- Original recursive output computations are retained in the actual
fixed-base path model. Relative Kan gives a guarded denominator at
its lower endpoint, with strict coverage by constant paths. -/
theorem relativeLower_denominator
    (kan : ∀ sort, Kan Cofibrations.original (over.component sort)) :
    Denominator covers (relativeEndpoint covers program laws complete over false) :=
  ⟨⟨fun sort => fixedLowerUniform (over.component sort) (kan sort)⟩,
    Denominator.rows_of_split covers (relativeUnit covers program laws complete over)
      (unit_endpoint covers program laws complete over false)⟩

end FixedBasePaths

end ActualModels

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.OperationalPullbacks
