import CubicalSignaturePrintedBodyAppend
import CubicalSignatureFiniteRelativeCompilation

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrintedRawCompiler.PrintedDependentAppend

open LedgerIteration
open DeclarativeRaw.Named (Names)
open OrdinalRawCompiler (Position)
open PrintedHeaderAppend (oldPosition newPosition)
open NumericWrittenBody.SparseWrittenDomains (TextModule)
open AppendConstruction
open FiniteRawScope

universe m

def rootSum (n k : Nat) (root : Position.{m} (n+k)) : Position.{m} n ⊕ Position.{m} k :=
  Fin.addCases (fun i => Sum.inl (ULift.up i)) (fun i => Sum.inr (ULift.up i)) root.down

theorem rootSum_old {n k : Nat} (root : Position.{m} n) :
    rootSum n k (oldPosition k root) = Sum.inl root := by
  simp [rootSum, oldPosition, Fin.addCases_left]

theorem rootSum_new {n k : Nat} (root : Position.{m} k) :
    rootSum n k (newPosition n root) = Sum.inr root := by
  simp [rootSum, newPosition, Fin.addCases_right]

section Append

variable {Label Var Token Left Right : Type m} {n k : Nat}
  [DecidableEq Var] [DecidableEq Token] [DecidableEq Left] [DecidableEq Right]
  (first : Header Label Var Token Left n) (next : Header Label Var Token Right k)

set_option hygiene false in
local notation "Ordinal" => (PrintedHeaderAppend.append first next).lower.table
set_option hygiene false in
local notation "SumTable" => ProfileCompiler.Table.append first.lower.table next.lower.table

/-- The executable printed reader and the relative compiler use the
    same lexical names. Only the ordinal root is decoded to a tag. -/
theorem summed_lookup (name : Left ⊕ Right) :
    (SumTable).names.lookup name = ((Ordinal).names.lookup name).map (rootSum n k) := by
  cases name with
  | inl label =>
    change (first.lower.table.names.lookup label).map Sum.inl = _
    rw [PrintedHeaderAppend.old_lookup first next label, Option.map_map]
    exact congrArg (fun move => (first.lower.table.names.lookup label).map move)
      (funext fun root => (rootSum_old root).symm)
  | inr label =>
    change (next.lower.table.names.lookup label).map Sum.inr = _
    rw [PrintedHeaderAppend.new_lookup first next label, Option.map_map]
    exact congrArg (fun move => (next.lower.table.names.lookup label).map move)
      (funext fun root => (rootSum_new root).symm)

theorem summed_declaration (root : Position.{m} (n+k)) :
    (Ordinal).declare root = (SumTable).declare (rootSum n k root) := by
  rcases (PrintedBodyAppend.ordinalPartition n k).choose root with ⟨old,rfl⟩ | ⟨fresh,rfl⟩
  · rw [rootSum_old]
    exact congrArg (fun p => (p.lower ([] : Bindings Var PEmpty)).written)
      (PrintedHeaderAppend.old_profile first next old)
  · rw [rootSum_new]
    exact congrArg (fun p => (p.lower ([] : Bindings Var PEmpty)).written)
      (PrintedHeaderAppend.new_profile first next fresh)

theorem summed_table :
    (Ordinal) = HeaderInclusion.table (target := SumTable) (Ordinal).names (rootSum n k) := by
  change ProfileCompiler.Table.mk (Ordinal).names _ = ProfileCompiler.Table.mk (Ordinal).names _
  exact congrArg (ProfileCompiler.Table.mk (Ordinal).names) (funext (summed_declaration first next))

/-- Readdress all parsed terms into the actual table used by the
    dependent append compiler. Full optional lookup, including a
    rejected external tape, is preserved. -/
def summedInclusion : RawInclusion (Ordinal) (SumTable) :=
  RawInclusion.retagSource (summed_table first next).symm
    (HeaderInclusion.rawInclusion (Ordinal).names (rootSum n k) id (summed_lookup first next))

theorem summed_raw_lookup (name : ProfileCompiler.Table.HeadName (RootLabel := Left ⊕ Right) (Token := Token)) :
    (SumTable).rawLookup name = ((Ordinal).rawLookup name).map (summedInclusion first next).apply := by
  have spell := RawInclusion.retag_name (summed_table first next).symm
    (HeaderInclusion.rawInclusion (target := SumTable) (Ordinal).names (rootSum n k) id (summed_lookup first next))
  exact (congrArg (SumTable).rawLookup (congrFun spell name)).symm.trans ((summedInclusion first next).lookup name)

private abbrev FreshText := TextModule (Label := Label) (Var := Var) (Token := Token) (Root := Left ⊕ Right)

private def isFresh (name : ProfileCompiler.Table.HeadName (RootLabel := Left ⊕ Right) (Token := Token)) : Bool :=
  match (Ordinal).rawLookup name with
  | none => false
  | some operation =>
    match rootSum n k operation.1 with
    | .inl _ => false
    | .inr _ => true

private theorem isFresh_iff (name : ProfileCompiler.Table.HeadName (RootLabel := Left ⊕ Right) (Token := Token)) :
    isFresh first next name ↔ ∃ operation fresh, (Ordinal).rawLookup name = some operation ∧
      rootSum n k operation.1 = Sum.inr fresh := by
  unfold isFresh
  cases selected : (Ordinal).rawLookup name with
  | none => simp
  | some op =>
    cases root : rootSum n k op.1 with
    | inl _ => simp [root]
    | inr _ => simp [root]

/-- The domain section may only assign new operations. New terms
    and law subjects still use the entire qualified lexical scope. -/
def freshOverrides (written : FreshText (Label := Label) (Var := Var) (Token := Token) (Left := Left) (Right := Right)) : Bool :=
  written.overrides.all fun line => isFresh first next line.subject

theorem freshOverrides_iff (written : FreshText (Label := Label) (Var := Var) (Token := Token) (Left := Left) (Right := Right)) :
    freshOverrides first next written ↔ ∀ line ∈ written.overrides,
      ∃ operation fresh, (Ordinal).rawLookup line.subject = some operation ∧ rootSum n k operation.1 = Sum.inr fresh := by
  unfold freshOverrides
  rw [List.all_eq_true]
  exact forall_congr' fun line => forall_congr' fun _ => isFresh_iff first next line.subject

section Resolve

variable [DecidableEq Label] (raw : NumericSortCompiler.Table Label)
  (bounded : raw.InBounds) (laws : (raw.restore bounded).Laws)
  (written : FreshText (Label := Label) (Var := Var) (Token := Token) (Left := Left) (Right := Right))

def resolveFresh : Option (Source (J := (raw.restore bounded).category laws) (PrintedHeaderAppend.append first next)) :=
  if freshOverrides first next written then
    written.resolve (PrintedHeaderAppend.append first next) raw bounded laws
  else none

theorem resolveFresh_iff {source : Source (J := (raw.restore bounded).category laws) (PrintedHeaderAppend.append first next)} :
    resolveFresh first next raw bounded laws written = some source ↔
      freshOverrides first next written ∧
        written.resolve (PrintedHeaderAppend.append first next) raw bounded laws = some source := by
  unfold resolveFresh
  split <;> simp_all

end Resolve

section Additions

variable {J : SortCategory.{m,m}}
  (parsed : Source (J := J) (PrintedHeaderAppend.append first next))

/-- The fresh clauses are read in the wider ordinal namespace and
    readdressed into the actual dependent append table. Earlier
    domains never come from the newly supplied text. -/
def additions : Additions (J := J) first.lower.table next.lower.table where
  arguments op :=
    let ordinal := PrintedHeaderAppend.newInclusion first next
    let relative := summedInclusion first next
    let read := relative.domains (parsed.lower.body.arguments (ordinal.apply op))
    cast (congrArg (Domains (J := J) (SumTable)) (ordinal.layout op)) read
  IndexLaw := parsed.lower.body.IndexLaw
  index name := (summedInclusion first next).equation (parsed.lower.body.index name)
  Identity := parsed.lower.body.Identity
  identity name := (summedInclusion first next).cell (parsed.lower.body.identity name)

/-- The resolved numeric ordinal address is the actual fresh
    dependent law address, with its original target profile. -/
theorem fresh_index (old : Body (J := J) first.lower.table)
    (position : Position.{m} parsed.indexCount) :
    (Body.append _ _ old (additions first next parsed)).index
      (Sum.inr (parsed.lower.indexAddress position).2.2) =
      (summedInclusion first next).equation ((parsed.indexed position).2.2.lower) :=
  rfl

theorem fresh_cell (old : Body (J := J) first.lower.table)
    (position : Position.{m} parsed.cellCount) :
    (Body.append _ _ old (additions first next parsed)).identity (Sum.inr position) =
      (summedInclusion first next).cell ((parsed.cells position).lower) :=
  rfl

end Additions

end Append

section Compile

variable {Label Var Token Left Right : Type m} {n k : Nat} {S : DirectedStages.{m}}
  [DecidableEq Label] [DecidableEq Var] [DecidableEq Token] [DecidableEq Left] [DecidableEq Right]
  (first : Header Label Var Token Left n) (next : Header Label Var Token Right k)
  (raw : NumericSortCompiler.Table Label)
  (chain : ∀ bounded laws, DiagramChain.{m,m,m,m} S ((raw.restore bounded).category laws))
  {oldText : TextModule (Label := Label) (Var := Var) (Token := Token) (Root := Left)}
  (old : raw.Resolved (oldText.resolve first raw) chain)
  (written : TextModule (Label := Label) (Var := Var) (Token := Token) (Root := Left ⊕ Right))

set_option hygiene false in
local notation "Sorting" => raw.restore old.bounded
set_option hygiene false in
local notation "Category" => (Sorting).category old.law
set_option hygiene false in
local notation "Chain" => chain old.bounded old.law
set_option hygiene false in
local notation "FreshSource" => Source (J := Category) (PrintedHeaderAppend.append first next)

def earlierStage : AdaptiveSequential.Stage (VarLabel := Var) (Token := Token) (Chain)
    (Sorting).sortReader (Sorting).sortEquality :=
  ⟨Position n, Left, first.lower.table, old.source.lower.body, old.compiled⟩

set_option hygiene false in
local notation "Earlier" => earlierStage first raw chain old

def additionLayouts (parsed : FreshSource) :
    RelativeCompilation.AddedLayouts (earlier := Earlier) (additions first next parsed) where
  roots := ConstructorOperands.Layout.ordinal k
  binders root := (next.lower.declarations root).layouts
  indices := parsed.lower.indexCover
  cells := AdaptiveGuards.ArityLayout.cover (ConstructorOperands.Layout.ordinal parsed.cellCount)

structure Result where
  parsed : FreshSource
  read : resolveFresh first next raw old.bounded old.law written = some parsed
  compiled : RelativeCompilation.Accepted (earlier := Earlier) (additions first next parsed)

set_option hygiene false in
local notation "Run" => Result first next raw chain old written

/-- Execute new finite checks in the widened scope of the ordinary
    dependent append and return its repeatable compiler package. -/
def compile : Option (Run) :=
  (resolveFresh first next raw old.bounded old.law written).attach.bind fun source =>
    (RelativeCompilation.execute (earlier := Earlier) (added := additions first next source.val)
      (Sorting).arrowEquality old.source.lower.layouts (additionLayouts first next raw chain old source.val)).map
      fun compiled => ⟨source.val, source.property, compiled⟩

private theorem after_resolve {parsed : FreshSource}
    (found : resolveFresh first next raw old.bounded old.law written = some parsed) :
    compile first next raw chain old written =
      (AdaptiveSequential.check
        (Body.append first.lower.table next.lower.table old.source.lower.body (additions first next parsed))
        (Chain) (Sorting).sortReader (Sorting).sortEquality).map fun result => (⟨parsed, found, result⟩ : Run) := by
  unfold compile
  rw [Option.attach_eq_some _ ⟨parsed, found⟩, Option.bind_some]
  exact congrArg (Option.map (fun compiled => (⟨parsed, found, compiled⟩ : Run)))
    (RelativeCompilation.execute_exact (earlier := Earlier) (Sorting).arrowEquality
      old.source.lower.layouts (additionLayouts first next raw chain old parsed))

theorem compile_replay (accepted : Run) :
    compile first next raw chain old written = some accepted := by
  rcases accepted with ⟨parsed, found, compiled⟩
  exact (after_resolve first next raw chain old written found).trans
    (congrArg (Option.map (fun output => (⟨parsed, found, output⟩ : Run)))
      (AdaptiveSequential.check_replay _ compiled))

/-- Acceptance is exact for the actual dependent append, including
    all scoped tests on cross-block references. -/
theorem compile_iff :
    (compile first next raw chain old written).isSome ↔
      ∃ parsed, resolveFresh first next raw old.bounded old.law written = some parsed ∧
        (AdaptiveSequential.check
          (Body.append first.lower.table next.lower.table old.source.lower.body (additions first next parsed))
          (Chain) (Sorting).sortReader (Sorting).sortEquality).isSome := by
  constructor
  · intro success
    let accepted := (compile first next raw chain old written).get success
    exact ⟨accepted.parsed, accepted.read,
      Option.isSome_of_eq_some (AdaptiveSequential.check_replay _ accepted.compiled)⟩
  · rintro ⟨parsed, found, yes⟩
    let out := (AdaptiveSequential.check
      (Body.append first.lower.table next.lower.table old.source.lower.body (additions first next parsed))
      (Chain) (Sorting).sortReader (Sorting).sortEquality).get yes
    exact Option.isSome_of_eq_some (compile_replay first next raw chain old written ⟨parsed, found, out⟩)

/-- Once the new text has resolved, the finite dependent compiler
    succeeds precisely when all fresh scoped clauses and their
    actual guard demands succeed. The old certificates supply the
    inherited obligations. -/
theorem compile_iff_added {parsed : FreshSource}
    (found : resolveFresh first next raw old.bounded old.law written = some parsed)
    (header : ProfileCompiler.Table.Checked (J := Category) (Sorting).sortReader next.lower.table) :
    (compile first next raw chain old written).isSome ↔
      ∃ reading : NewRead ((Earlier).compiled.headers) header (additions first next parsed)
          (Sorting).sortEquality DeclarativeRaw.Assembly.classical,
        AdaptiveSequential.AddedChecks (Earlier) header (additions first next parsed) reading := by
  have checked := AdaptiveSequential.check_iff_reads_and_added (Earlier) header (additions first next parsed)
  refine Iff.trans (compile_iff first next raw chain old written) (Iff.trans ?_ checked)
  constructor
  · rintro ⟨selected, same, good⟩
    have agrees := Option.some.inj (same.symm.trans found)
    cases agrees
    exact good
  · intro good
    exact ⟨parsed, found, good⟩

namespace Result

variable (accepted : Run)

def upper : AdaptiveSequential.Stage (VarLabel := Var) (Token := Token) (Chain)
    (Sorting).sortReader (Sorting).sortEquality :=
  RelativeCompilation.Accepted.stage accepted.compiled

noncomputable def step : AdaptiveSequential.Step (Earlier) :=
  RelativeCompilation.Accepted.step accepted.compiled

theorem step_exact :
    (accepted.step first next raw chain old written).next = accepted.upper first next raw chain old written :=
  RelativeCompilation.Accepted.step_stage accepted.compiled

theorem old_context (op : (Earlier).signature.Operation) :
    (accepted.step first next raw chain old written).next.written.domains.context
        (OperationReindex.operation (accepted.step first next raw chain old written).next.signature Sum.inl op) =
      OperationReindex.context (accepted.step first next raw chain old written).next.signature Sum.inl
        ((Earlier).written.domains.context op) :=
  RelativeCompilation.Accepted.retained_context accepted.compiled op

/-- Index equations and both signed cell laws are kept at the old
    interpretation. The same acceptance supplies a relative step. -/
theorem old_equation {i d} (law : (Earlier).written.Law i d) :
    ∃ kept : (accepted.step first next raw chain old written).next.written.Law i d,
      (accepted.step first next raw chain old written).next.written.equation kept =
        OperationReindex.equation (accepted.step first next raw chain old written).next.signature
          Sum.inl ((Earlier).written.equation law) :=
  RelativeCompilation.Accepted.retained_equation accepted.compiled law

/-- Every actual old typed proof in an earlier scope remains
    licensed after the finite dependent append. -/
theorem old_guard {arity : Arity (Category)} (ctx : Signature.Context ((Earlier).signature) arity)
    {i d} (code : Signature.Code ((Earlier).signature) arity.scope i d)
    (proof : code.Licensed ((Earlier).written.domains) (Chain) (AdaptiveGuards.Writer ctx)) :
    (OperationReindex.code (accepted.step first next raw chain old written).next.signature Sum.inl code).Licensed
      ((accepted.step first next raw chain old written).next.written.domains) (Chain)
      (AdaptiveGuards.Writer (OperationReindex.context (accepted.step first next raw chain old written).next.signature Sum.inl ctx)) :=
  AdaptiveGuards.licensed_reindex (accepted.step first next raw chain old written).next.signature
    Sum.inl ((Earlier).written.domains) ((accepted.step first next raw chain old written).next.written.domains)
    (accepted.old_context first next raw chain old written) ctx code proof

end Result
end Compile

namespace Example

open ConstructorCharts NumericWrittenBody

private def sorting : NumericSortCompiler.Table String where
  count := 1
  labels _ := "one"
  homCount _ _ := 1
  identity _ := 0
  compose _ _ _ _ _ := 0

private def unitDiagram (J : SortCategory.{0,0}) : Diagram.{0,0,0} J where
  carrier _ := {
    At _ := Unit
    restrict value _ := value
    identity _ := rfl
    compose _ _ _ := rfl
    congruent := by intros; rfl }
  arrow _ := ⟨fun value => value, fun _ _ => rfl⟩
  identity _ := rfl
  compose _ _ _ := rfl

private def chain (bounded : sorting.InBounds) (laws : (sorting.restore bounded).Laws) :
    DiagramChain DirectedStages.natural ((sorting.restore bounded).category laws) where
  stage _ := unitDiagram _
  advance _ := ⟨fun _ => ⟨fun value => value, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  identity _ := rfl
  compose _ _ _ := rfl

private def oldHeader : Header String String String String 1 where
  labels _ := "point"
  declarations _ := .result (.literal "one" 0)

private def oldText : TextModule (Label := String) (Var := String) (Token := String) (Root := String) where
  overrides := []
  indexCount := 1
  indexed _ := {
    subject := ("point", [])
    observe := ⟨⟨"one", "one", 0⟩, 0, 0, Fin.elim0⟩
    bindings := []
    rhs := .call ("point", []) 0 (fun position => position.down.elim0) }
  cellCount := 0
  cells position := position.down.elim0

private def newHeader : Header String String String String 2 where
  labels root := if root.down.val = 0 then "copy" else "path"
  declarations root := .result (.literal "one" root.down.val)

private def reference (label : String) : Text String String String (String ⊕ String) :=
  .call (.inl label, []) 0 (fun position => position.down.elim0)

private def addedText (endpointName : String) (overwrite : Bool) :
    TextModule (Label := String) (Var := String) (Token := String) (Root := String ⊕ String) where
  overrides := if overwrite then [⟨(.inl "point", []), [], []⟩] else []
  indexCount := 1
  indexed _ := {
    subject := (.inr "copy", [])
    observe := ⟨⟨"one", "one", 0⟩, 0, 0, Fin.elim0⟩
    bindings := []
    rhs := reference "point" }
  cellCount := 1
  cells _ := ⟨(.inr "path", []), 0, [], fun side => reference (if side then endpointName else "point")⟩

/-- A valid name of an inherited operation cannot be reused to replace
    its accepted domain, even if the line would supply no new guard. -/
theorem rejects_overwriting_old_domain :
    freshOverrides oldHeader newHeader (addedText "point" true) = false :=
  rfl

/-- The same actual old qualified reference is visible in the raw
    table sent to the dependent compiler. -/
theorem finds_old_constructor_in_joint_body :
    ((ProfileCompiler.Table.append oldHeader.lower.table newHeader.lower.table).rawLookup
      (.inl "point", [])).map (fun found => found.1) = some (Sum.inl (ULift.up 0)) :=
  rfl

def accepts (endpointName : String) (overwrite : Bool) : Bool :=
  match oldText.compile oldHeader sorting chain with
  | none => false
  | some old => (compile oldHeader newHeader sorting chain old (addedText endpointName overwrite)).isSome

#guard accepts "point" false
#guard !(accepts "missing" false)
#guard !(accepts "point" true)

end Example

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrintedRawCompiler.PrintedDependentAppend
