import CubicalSignatureWrittenHITExample
import CubicalSignatureGeneratedProfiles
import CubicalSignatureAllFaces

namespace NatCubical.Glue.Sections.SignatureGeneratedHITExample

open PrincipalMatching PrincipalMatching.DecodedConstructors
open PrincipalMatching.DecodedConstructors.ProfileCompiler
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent
open AppendConstruction.AdaptiveSequential
open LedgerIteration ConstructorCharts
open DeclarativeRaw.Named (Names)
open OrdinalRawCompiler (Position Header Source ordinalNames)
open BoundSides (CubeSub)
open GeneratedProfiles
open SignatureIdentityCompiler SignatureSurface SignatureLexicalTypeClosure SignatureCompleteSignature

private abbrev sorts := UnboundedProfile.sorts
private abbrev chain := UnboundedProfile.chain

private def unused {A : Type} : Names Unit A where
  lookup _ := none
  denotes _ _ := False
  exact _ _ := by simp

private def universes : UniverseDeclarations Unit Unit sorts where
  declared :=
    { lookup := fun _ => some ()
      denotes := fun _ sort => () = sort
      exact := fun _ _ => ⟨Option.some.inj, congrArg some⟩ }
  interpret _ := ()

private def sortEq : DecidableEq sorts.Obj := inferInstanceAs (DecidableEq Unit)
private def arrowEq (i k : sorts.Obj) : DecidableEq (sorts.Hom i k) := inferInstanceAs (DecidableEq Unit)

inductive Boundary
  | base
  | loop

private def Boundary.position : Boundary → Nat
  | .base => 0
  | .loop => 1

private abbrev InputType := CellType Unit Unit Boundary

def baseType : InputType := .decode (.sort ())
def loopType : InputType := .identity baseType .base .base
def squareType : InputType := .identity loopType .loop .loop

private def declarationAt (root : Position 3) : InputType :=
  Fin.cases baseType (Fin.cases loopType (fun _ => squareType)) root.down

def constructors : ConstructorTable Unit Unit Unit (Position 3) (ULift Nat) Boundary where
  names := ordinalNames 3
  declare root := .result unused (declarationAt root)

def source : GeneratedProfiles.Source Unit Unit Unit Unit (Position 3) (ULift Nat) Boundary sorts :=
  ⟨universes, constructors⟩

-- The finite reader uses precisely the profiles computed from the source.
private def header : Header Unit Unit Unit (ULift Nat) 3 where
  names := constructors.names
  declarations root := .result unused (declarationAt root).shape

theorem generated_table : header.table = constructors.table := rfl

private noncomputable abbrev host := SignatureWrittenHITExample.lexicalHost

private def toLexical {signature : InterleavedSignature sorts} {registry : HeadResolution.Registry signature}
    (prior : Nat) : InputType → SignatureLargeFormations.Raw (SignatureCompleteTerms.Raw registry)
  | .decode _ => .decode (.localVar prior)
  | .identity _ left right =>
    .decode (.memberIdentity (.localVar (prior - 1 - left.position)) (.localVar (prior - 1 - right.position)))

def lexical {signature : InterleavedSignature sorts} {registry : HeadResolution.Registry signature} :
    List (SignatureLargeFormations.Raw (SignatureCompleteTerms.Raw registry)) :=
  [.typeUniverse, toLexical 0 baseType, toLexical 1 loopType, toLexical 2 squareType]

private noncomputable def conversions : SignatureSurface.Host.{0} where
  lookup _ _ := none
  names _ _ _ := False
  lookup_exact _ _ _ := by simp
  converts := Eq
  decide _ _ := Classical.propDecidable _
  sound := id

private theorem selfIdentity {Γ : Context.{0}} (locals : Locals Γ)
    (code : Term Γ russellUniverse.{0}) :
    let step := bind locals (.decoded code)
    ∃ identity,
      Types.Derives host step.formation.total step.locals
        (.decode (.memberIdentity (.localVar 0) (.localVar 0))) (.decoded identity) := by
  let pointType : TypeForm Γ := .decoded code
  let step := bind locals pointType
  let point := Value.boundVariable (TypeAt.here pointType)
  obtain ⟨atType, member, reads⟩ : ∃ (atType : Map step.formation.total russellUniverse.{0})
      (member : MemberAt atType), point.eraseCore = some (.member atType member) := ⟨_, _, rfl⟩
  let identityHost := conversions
  obtain ⟨identity, computed⟩ := (Binding.ordinaryIdentity_succeeds identityHost
    (.member atType member) (.member atType member)).mpr
    (show identityHost.converts atType atType from rfl)
  have typed : host.term step.formation.total step.locals (.memberIdentity (.localVar 0) (.localVar 0)) =
      some (.core (.code identity)) := by
    change (do
      let left ← point.eraseCore
      let right ← point.eraseCore
      let path ← Binding.ordinaryIdentity identityHost left right
      return Value.core (.code path)) = _
    rw [reads]
    exact congrArg (fun found => found.bind (fun name => some (Value.core (.code name)))) computed
  exact ⟨identity, .decode ((host.code_iff _ _ _ _).mpr ⟨.core (.code identity), typed, rfl⟩)⟩

theorem lexical_accepts (Γ : Context.{0}) :
    ∃ checked, SignatureCompleteSignature.elaborate host Γ [] lexical = some checked := by
  let universeType : TypeForm Γ := .universeType
  let first := bind [] universeType
  let name := Value.boundVariable (TypeAt.here universeType)
  obtain ⟨code, found⟩ : ∃ code : Term first.formation.total russellUniverse.{0},
      name.eraseCore = some (.code code) := ⟨_, rfl⟩
  have firstRead : host.code first.formation.total first.locals (.localVar 0) = some code :=
    (host.code_iff _ _ _ _).mpr ⟨name, rfl, found⟩
  let base := bind first.locals (.decoded code)
  obtain ⟨loop, loopRead⟩ := selfIdentity first.locals code
  let loopStep := bind base.locals (.decoded loop)
  obtain ⟨square, squareRead⟩ := selfIdentity base.locals loop
  let squareStep := bind loopStep.locals (.decoded square)
  refine ⟨.extend first (.extend base (.extend loopStep (.extend squareStep .empty))), ?_⟩
  apply (elaborate_iff host).mpr
  exact .extend ⟨universeType, .universeType Γ [], rfl⟩
    (.extend ⟨.decoded code, .decode firstRead, rfl⟩
      (.extend ⟨.decoded loop, loopRead, rfl⟩ (.extend ⟨.decoded square, squareRead, rfl⟩ (.empty _ _))))


private def name (position : Nat) : Table.HeadName (RootLabel := ULift Nat) (Token := Unit) :=
  (ULift.up position, [])

private def call (boundary : Boundary) : Independent.Term (J := sorts) constructors.table :=
  .call (name boundary.position) fun _ slot => slot.elim

private def sideAt (index : Position 2) : Bool := index.down.val = 1

private def loopFaces : AllFaces.WrittenCell (J := sorts) constructors.table where
  subject := name 1
  sort := ()
  dimension := 0
  names _ := unused
  endpoints _ axis side := call (loopType.endpointAt axis side)

def squareFaces : AllFaces.WrittenCell (J := sorts) constructors.table where
  subject := name 2
  sort := ()
  dimension := 1
  names _ := unused
  endpoints _ axis side :=
    let written := call (squareType.endpointAt axis side)
    if axis.val = 0 then written else .restrict 0 1 CubeSub.weaken written

theorem loop_faces_generated : loopFaces =
    AllFaces.WrittenCell.fromNamedTower (table := constructors.table) loopType (name 1) () 0
      (fun _ => unused) (fun _ => call) rfl := by
  unfold loopFaces AllFaces.WrittenCell.fromNamedTower AllFaces.WrittenCell.fromTower
  congr
  funext ref coordinate side
  refine Fin.cases ?_ (fun impossible => impossible.elim0) coordinate
  rfl

theorem square_faces_generated : squareFaces =
    AllFaces.WrittenCell.fromNamedTower (table := constructors.table) squareType (name 2) () 1
      (fun _ => unused) (fun _ => call) rfl := by
  unfold squareFaces AllFaces.WrittenCell.fromNamedTower AllFaces.WrittenCell.fromTower
  congr
  funext ref coordinate side
  refine Fin.cases ?_ (fun earlier => ?_) coordinate
  · rfl
  · obtain rfl : earlier = 0 := Fin.ext (by have := earlier.isLt; omega)
    have weaken : (CubeSub.weaken : CubeSub 0 1) = AllFaces.forgetRecent 1 1 := funext (fun dim => dim.elim0)
    change Independent.Term.restrict 0 1 CubeSub.weaken _ =
      Independent.Term.restrict 0 1 (AllFaces.forgetRecent 1 1) _
    rw [weaken]
    rfl

def raw : Source (J := sorts) header where
  arguments _ := .empty
  indexCount := 2
  indexed index := ⟨(), 1, squareFaces.olderLaw (0 : Fin 1) (sideAt index)⟩
  cellCount := 2
  cells index := if sideAt index then squareFaces.cell else loopFaces.cell

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2200000 in
theorem raw_accepts : (raw.compile chain universes.names sortEq arrowEq).isSome := by decide

def accepted := (raw.compile chain universes.names sortEq arrowEq).get raw_accepts

theorem head_accepts : source.check DeclarativeRaw.Assembly.classical = some accepted.headers :=
  Table.check_replay _ _ _ DeclarativeRaw.Assembly.classical_complete accepted.headers

theorem adaptive_accepts : check (table := constructors.table) raw.body chain universes.names sortEq = some accepted :=
  (raw.compile_exact chain universes.names sortEq arrowEq).symm.trans (Option.some_get raw_accepts).symm

structure Checked (Γ : Context.{0}) where
  telescope : SignatureDeclarationTelescope.Telescope Locals Γ
  adaptive : Compiled chain universes.names sortEq raw.body

/-- Both checkers read types and boundary names from the same source declarations. -/
noncomputable def compile (Γ : Context.{0}) : Option (Checked Γ) :=
  match SignatureCompleteSignature.elaborate host Γ [] lexical with
  | none => none
  | some telescope =>
    match check (table := constructors.table) raw.body chain universes.names sortEq with
    | none => none
    | some adaptive => some ⟨telescope, adaptive⟩

theorem compiles (Γ : Context.{0}) : ∃ telescope, compile Γ = some ⟨telescope, accepted⟩ := by
  obtain ⟨telescope, formed⟩ := lexical_accepts Γ
  refine ⟨telescope, ?_⟩
  unfold compile
  rw [formed, adaptive_accepts]

def loopCell : accepted.written.Identity := ULift.up (0 : Fin 2)
def squareCell : accepted.written.Identity := ULift.up (1 : Fin 2)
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

private theorem row_exists (op : accepted.headers.signature.Operation)
    (env : (accepted.headers.signature.head op).inputs.scope.Env carrier)
    (valid : (accepted.written.domains.context op).Valid model env) : Nonempty (model.Row op) := by
  obtain ⟨row, _⟩ := (accepted.argument_fibres model (accepted.free_is_source_model seed) op env).mp valid
  exact ⟨row⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2200000 in
theorem base_row_exists : Nonempty (model.Row baseOp) :=
  row_exists baseOp (fun slot => slot.elim) True.intro

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2200000 in
theorem loop_row_exists : Nonempty (model.Row (accepted.written.cell loopCell)) :=
  row_exists _ (fun slot => slot.elim) True.intro

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2200000 in
theorem square_row_exists : Nonempty (model.Row (accepted.written.cell squareCell)) :=
  row_exists _ (fun slot => slot.elim) True.intro

private def oldLaw (side : Bool) : accepted.written.Law () 1 :=
  .index (raw.indexAddress (ULift.up (if side then (1 : Fin 2) else (0 : Fin 2)))).2.2

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2200000 in
theorem loop_endpoint_code (side : Bool) :
    (accepted.written.identity loopCell).endpoint side = .apply baseOp (fun slot => slot.elim) := by
  cases side <;>
    (change Signature.Code.apply baseOp _ = _; congr <;> funext slot <;> exact slot.elim)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2200000 in
theorem square_endpoint_code (side : Bool) :
    (accepted.written.identity squareCell).endpoint side =
      .apply (accepted.written.cell loopCell) (fun slot => slot.elim) := by
  cases side <;>
    (change Signature.Code.apply (accepted.written.cell loopCell) _ = _; congr <;> funext slot <;> exact slot.elim)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2200000 in
theorem square_older_code (side : Bool) :
    (accepted.written.equation (oldLaw side)).result = .restrict CubeSub.weaken (.apply baseOp (fun slot => slot.elim)) := by
  cases side <;> (
    change Signature.Code.restrict CubeSub.weaken (.apply baseOp _) = _
    congr <;> funext slot <;> exact slot.elim)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2200000 in
theorem loop_at_base (loop : model.Row (accepted.written.cell loopCell)) (base : model.Row baseOp)
    (side : Bool) : (carrier.carrier ()).restrict (model.output loop) (CubeSub.close side) = model.output base := by
  have eval := (accepted.original_endpoint model (accepted.free_is_source_model seed) loopCell side loop).2
  rw [loop_endpoint_code side] at eval
  exact TargetEvaluation.unique model _ (accepted.free_full seed).functional _ eval
    (.call _ base (fun slot => slot.elim))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2200000 in
theorem square_at_loop (square : model.Row (accepted.written.cell squareCell))
    (loop : model.Row (accepted.written.cell loopCell)) (side : Bool) :
    (carrier.carrier ()).restrict (model.output square) (CubeSub.close side) = model.output loop := by
  have eval := (accepted.original_endpoint model (accepted.free_is_source_model seed) squareCell side square).2
  rw [square_endpoint_code side] at eval
  exact TargetEvaluation.unique model _ (accepted.free_full seed).functional _ eval
    (.call _ loop (fun slot => slot.elim))

private def olderObservation (side : Bool) : Signature.Equation accepted.headers.signature () 1 where
  op := accepted.written.cell squareCell
  face := AllFaces.faceAt (1 : Fin 2) side
  project := ()
  result := .restrict CubeSub.weaken (.apply baseOp (fun slot => slot.elim))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4400000 in
theorem older_observation_exact (side : Bool) : accepted.written.equation (oldLaw side) = olderObservation side := by
  cases side
  case' false => let signed := false
  case' true => let signed := true
  all_goals
    exact congrArg (Signature.Equation.mk (accepted.written.cell squareCell)
      (AllFaces.faceAt (1 : Fin 2) signed) ()) (square_older_code signed)

private theorem computes {d : Nat} (law : accepted.written.Law () d)
    {equation : Signature.Equation accepted.headers.signature () d}
    (exactEquation : accepted.written.equation law = equation) (row : model.Row equation.op) :
    DemandTerm.Eval model (fun slot => model.input (op := equation.op) row slot)
      (equation.result.lower chain) ((equation.lower chain).observe (model.output (op := equation.op) row)) := by
  subst equation
  exact (accepted.free_original_law seed law row).2

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4400000 in
theorem square_at_base (square : model.Row (accepted.written.cell squareCell))
    (base : model.Row baseOp) (side : Bool) :
    (carrier.carrier ()).restrict (model.output square) (AllFaces.faceAt (1 : Fin 2) side) =
      (carrier.carrier ()).restrict (model.output base) CubeSub.weaken := by
  let equation := olderObservation side
  let env : (accepted.headers.signature.head equation.op).inputs.scope.Env carrier :=
    fun slot => model.input (op := equation.op) square slot
  have evaluated := computes (oldLaw side) (older_observation_exact side) square
  have prescribed : DemandTerm.Eval model env (equation.result.lower chain)
      ((carrier.carrier ()).restrict (model.output (op := baseOp) base) CubeSub.weaken) :=
    DemandTerm.Eval.restrict (records := model) (env := env) CubeSub.weaken
      (DemandTerm.Eval.call (records := model) (env := env) (op := baseOp) _ base (fun slot => slot.elim))
  have same := TargetEvaluation.unique model env (accepted.free_full seed).functional _ evaluated prescribed
  exact ((carrier.identity _).symm).trans same

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2200000 in
/-- The generated source produces a free model with the indicated loop
    and square. All four signed faces of the square are computed. -/
theorem end_to_end (Γ : Context.{0}) :
    ∃ checked : Checked Γ, compile Γ = some checked ∧ checked.adaptive = accepted ∧
      ∃ (base : (carrier.carrier ()).At 0) (loop : (carrier.carrier ()).At 1)
        (square : (carrier.carrier ()).At 2), ∀ side,
          (carrier.carrier ()).restrict loop (AllFaces.faceAt (0 : Fin 1) side) = base ∧
          (carrier.carrier ()).restrict square (AllFaces.faceAt (0 : Fin 2) side) = loop ∧
          (carrier.carrier ()).restrict square (AllFaces.faceAt (1 : Fin 2) side) =
            (carrier.carrier ()).restrict base CubeSub.weaken := by
  obtain ⟨telescope, checked⟩ := compiles Γ
  obtain ⟨base⟩ := base_row_exists
  obtain ⟨loop⟩ := loop_row_exists
  obtain ⟨square⟩ := square_row_exists
  refine ⟨⟨telescope, accepted⟩, checked, rfl, model.output base, model.output loop, model.output square, fun side => ?_⟩
  rw [AllFaces.faceAt_zero, AllFaces.faceAt_zero]
  exact ⟨loop_at_base loop base side, square_at_loop square loop side, square_at_base square base side⟩

end NatCubical.Glue.Sections.SignatureGeneratedHITExample
