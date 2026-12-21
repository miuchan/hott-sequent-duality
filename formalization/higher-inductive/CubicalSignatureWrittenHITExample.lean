import CubicalSignatureCompleteSignature
import CubicalSignatureOrdinalRawCompiler
import CubicalSignatureAdaptiveSourceSemantics

namespace NatCubical.Glue.Sections.SignatureWrittenHITExample

open SignatureIdentityCompiler SignatureSurface SignatureLexicalTypeClosure
open PrincipalMatching PrincipalMatching.DecodedConstructors
open PrincipalMatching.DecodedConstructors.ProfileCompiler
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent
open AppendConstruction.AdaptiveSequential
open LedgerIteration ConstructorCharts
open DeclarativeRaw.Named (Names)

private abbrev sorts := UnboundedProfile.sorts
private abbrev chain := UnboundedProfile.chain

/-- The endpoints of the single 1-cell are given as references to the
    preceding point declaration. -/
inductive PointRef where
  | base

structure Written where
  endpoints : Bool → PointRef

def circle : Written := ⟨fun _ => .base⟩

private def emptySignature : InterleavedSignature sorts where
  Constructor := PEmpty
  declare := PEmpty.elim

private def registry : HeadResolution.Registry emptySignature where
  constructors := ⟨fun _ => none, fun _ _ => False, by simp⟩
  binders name := name.elim

private def domains : Signature.Domains emptySignature.lower :=
  ⟨fun op => op.1.elim⟩

private def rows : DemandInterpretation (emptySignature.lower.profile chain) chain.colimit where
  Row op := op.1.elim
  input {op} _ _ := op.1.elim
  output {op} _ := op.1.elim

private theorem full : FullTarget rows (domains.templates chain) where
  functional {op} := op.1.elim
  eligible {op} := op.1.elim
  reverse {op} := op.1.elim

private noncomputable def identityHost : SignatureSurface.Host.{0} where
  lookup _ _ := none
  names _ _ _ := False
  lookup_exact _ _ _ := by simp
  converts := Eq
  decide _ _ := Classical.propDecidable _
  sound := id

private noncomputable def localCompiler : SignatureUnifiedSurface.LocalCompiler.{0} :=
  ⟨identityHost, fun _ _ => none⟩

private noncomputable def environment : SignatureUnifiedSurface.InfinitaryEnvironment.{0,0} domains rows where
  localCompiler := localCompiler
  host _ :=
    { read := fun _ => none
      operand := fun _ _ => False
      read_exact := by simp
      row := fun op => op.1.elim }
  result _ op := op.1.elim

private noncomputable def external : SignatureExternalProducts.Host.{0} :=
  ⟨localCompiler, fun _ _ => none, fun _ _ _ => none, fun _ _ => none⟩

noncomputable def lexicalHost :=
  SignatureCompleteSignature.fullHost registry environment external full
    (SignatureCompleteTerms.Supplier.classical registry environment)

private def lexicalPoint : PointRef → SignatureCompleteTerms.Raw registry
  | .base => .localVar 0

def Written.lexical (source : Written) :
    List (SignatureLargeFormations.Raw (SignatureCompleteTerms.Raw registry)) :=
  [.typeUniverse, .decode (.localVar 0),
    .decode (.memberIdentity (lexicalPoint (source.endpoints false)) (lexicalPoint (source.endpoints true)))]

theorem Written.lexical_accepts (source : Written) (Γ : Context.{0}) :
    ∃ checked, SignatureCompleteSignature.elaborate lexicalHost Γ [] source.lexical = some checked := by
  open SignatureCompleteSignature in
  let universeType : TypeForm Γ := .universeType
  let first := bind [] universeType
  let namedSort := Value.boundVariable (TypeAt.here universeType)
  obtain ⟨code, readSort⟩ : ∃ code : Term first.formation.total russellUniverse.{0},
      namedSort.eraseCore = some (.code code) := ⟨_, rfl⟩
  have firstRead : lexicalHost.code first.formation.total first.locals (.localVar 0) = some code :=
    (lexicalHost.code_iff _ _ _ _).mpr ⟨namedSort, rfl, readSort⟩
  let pointType : TypeForm first.formation.total := .decoded code
  let second := bind first.locals pointType
  let point := Value.boundVariable (TypeAt.here pointType)
  obtain ⟨type, atBase, readsBase⟩ : ∃ (type : Map second.formation.total russellUniverse.{0}) (atBase : MemberAt type),
      point.eraseCore = some (.member type atBase) := ⟨_, _, rfl⟩
  obtain ⟨loop, computes⟩ := (Binding.ordinaryIdentity_succeeds identityHost (.member type atBase) (.member type atBase)).mpr
    (show identityHost.converts type type from rfl)
  let endpoint := SignatureCompleteTerms.Raw.memberIdentity
    (lexicalPoint (source.endpoints false)) (lexicalPoint (source.endpoints true))
  have selects (side : Bool) : lexicalPoint (source.endpoints side) = .localVar 0 := by
    cases source.endpoints side
    rfl
  have loopRead : lexicalHost.term second.formation.total second.locals endpoint = some (.core (.code loop)) := by
    simp only [endpoint, selects]
    change (do
      let left ← point.eraseCore
      let right ← point.eraseCore
      let name ← Binding.ordinaryIdentity identityHost left right
      return Value.core (.code name)) = _
    rw [readsBase]
    exact congrArg (fun found => found.bind (fun name => some (Value.core (.code name)))) computes
  have formedLoop : lexicalHost.code second.formation.total second.locals endpoint = some loop :=
    (lexicalHost.code_iff _ _ _ _).mpr ⟨.core (.code loop), loopRead, rfl⟩
  refine ⟨.extend first (.extend second (.extend (bind second.locals (.decoded loop)) .empty)), ?_⟩
  apply (elaborate_iff lexicalHost).mpr
  exact .extend ⟨universeType, .universeType Γ [], rfl⟩
    (.extend ⟨pointType, .decode firstRead, rfl⟩
      (.extend ⟨.decoded loop, .decode formedLoop, rfl⟩ (.empty _ _)))

open OrdinalRawCompiler (Position Header Source ordinalNames)

private def unused {A : Type} : Names Unit A where
  lookup _ := none
  denotes _ _ := False
  exact _ _ := by simp

private def sortNames : Names Unit sorts.Obj where
  lookup _ := some ()
  denotes _ sort := () = sort
  exact _ _ := ⟨Option.some.inj, congrArg some⟩

private def sortEq : DecidableEq sorts.Obj := inferInstanceAs (DecidableEq Unit)
private def arrowEq (i k : sorts.Obj) : DecidableEq (sorts.Hom i k) := inferInstanceAs (DecidableEq Unit)

private def header : Header Unit Unit Unit (ULift Nat) 2 where
  names := ordinalNames 2
  declarations root := .result unused (.literal () root.down.val)

private def name (position : Nat) : Table.HeadName (RootLabel := ULift Nat) (Token := Unit) :=
  (ULift.up position, [])

private def rawPoint : PointRef → Independent.Term (J := sorts) header.table
  | .base => .call (name 0) fun _ slot => slot.elim

def Written.raw (source : Written) : Source (J := sorts) header where
  arguments _ := .empty
  indexCount := 0
  indexed index := index.down.elim0
  cellCount := 1
  cells _ := ⟨name 1, 0, fun _ => unused, fun _ side => rawPoint (source.endpoints side)⟩

structure Checked (source : Written) (Γ : Context.{0}) where
  telescope : SignatureDeclarationTelescope.Telescope SignatureCompleteSignature.Locals Γ
  adaptive : Compiled chain sortNames sortEq source.raw.body

/-- A single written source supplies the local identity formation and both
    named boundary terms of the guarded cubical presentation. -/
noncomputable def Written.compile (source : Written) (Γ : Context.{0}) : Option (Checked source Γ) :=
  match SignatureCompleteSignature.elaborate lexicalHost Γ [] source.lexical with
  | none => none
  | some telescope =>
    match check source.raw.body chain sortNames sortEq with
    | none => none
    | some adaptive => some ⟨telescope, adaptive⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem circle_raw_accepts : (circle.raw.compile chain sortNames sortEq arrowEq).isSome := by decide

def accepted := (circle.raw.compile chain sortNames sortEq arrowEq).get circle_raw_accepts

theorem circle_adaptive_accepts : check circle.raw.body chain sortNames sortEq = some accepted :=
  (circle.raw.compile_exact chain sortNames sortEq arrowEq).symm.trans (Option.some_get circle_raw_accepts).symm

theorem circle_compiles (Γ : Context.{0}) : ∃ telescope, circle.compile Γ = some ⟨telescope, accepted⟩ := by
  obtain ⟨telescope, checked⟩ := circle.lexical_accepts Γ
  refine ⟨telescope, ?_⟩
  unfold Written.compile
  rw [checked, circle_adaptive_accepts]

open BoundSides (CubeSub)

def cell : accepted.scope.direct.Cell := ULift.up (0 : Fin 1)

def baseOp : accepted.headers.signature.Operation := ⟨ULift.up 0, PUnit.unit⟩

private def noCubes : Presheaf.{0} where
  At _ := PEmpty
  restrict value _ := value.elim
  identity value := value.elim
  compose value _ _ := value.elim
  congruent value _ := value.elim

private def noGenerators : Diagram sorts where
  carrier _ := noCubes
  arrow _ := Map.identityMap noCubes
  identity _ := rfl
  compose _ _ _ := rfl

def seed : accepted.Rows noGenerators where
  Row _ := PEmpty
  input row _ := row.elim
  output row := row.elim

noncomputable abbrev carrier := accepted.Free seed
noncomputable abbrev model := accepted.freeRows seed

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
theorem base_row_exists : Nonempty (model.Row baseOp) := by
  let env : (accepted.headers.signature.head baseOp).inputs.scope.Env carrier := fun slot => slot.elim
  have valid : (accepted.written.domains.context baseOp).Valid model env := True.intro
  obtain ⟨row, _⟩ := (accepted.argument_fibres model (accepted.free_is_source_model seed) baseOp env).mp valid
  exact ⟨row⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
theorem loop_row_exists : Nonempty (model.Row (accepted.written.cell cell)) := by
  let op := accepted.written.cell cell
  let env : (accepted.headers.signature.head op).inputs.scope.Env carrier := fun slot => slot.elim
  have valid : (accepted.written.domains.context op).Valid model env := True.intro
  obtain ⟨row, _⟩ := (accepted.argument_fibres model (accepted.free_is_source_model seed) op env).mp valid
  exact ⟨row⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
/-- Both checked endpoint codes select the constructor named by the source. -/
theorem endpoint_code (side : Bool) :
    (accepted.written.identity cell).endpoint side = .apply baseOp (fun slot => slot.elim) := by
  cases side <;> (change Signature.Code.apply baseOp _ = _; congr <;> funext slot <;> exact slot.elim)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
theorem loop_restricts_to_base (loop : model.Row (accepted.written.cell cell)) (base : model.Row baseOp)
    (side : Bool) : (carrier.carrier ()).restrict (model.output loop) (CubeSub.close side) = model.output base := by
  have evaluated := (accepted.original_endpoint model (accepted.free_is_source_model seed) cell side loop).2
  rw [endpoint_code] at evaluated
  exact TargetEvaluation.unique model _ (accepted.free_full seed).functional _ evaluated
    (DemandTerm.Eval.call (records := model) (env := fun slot => model.input loop slot) _ base (fun slot => slot.elim))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
/-- The two checks succeed on the same written source and the resulting
    free model contains the point and the 1-cell with the prescribed faces. -/
theorem circle_end_to_end (Γ : Context.{0}) :
    ∃ checked : Checked circle Γ, circle.compile Γ = some checked ∧ checked.adaptive = accepted ∧
      ∃ (base : (carrier.carrier ()).At 0) (loop : (carrier.carrier ()).At 1),
        ∀ side, (carrier.carrier ()).restrict loop (CubeSub.close side) = base := by
  obtain ⟨telescope, compiled⟩ := circle_compiles Γ
  obtain ⟨base⟩ := base_row_exists
  obtain ⟨loop⟩ := loop_row_exists
  exact ⟨⟨telescope, accepted⟩, compiled, rfl, model.output base, model.output loop,
    fun side => loop_restricts_to_base loop base side⟩

end NatCubical.Glue.Sections.SignatureWrittenHITExample
