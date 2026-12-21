import CubicalSignatureComputedBasedRows
import CubicalSignatureBasedJReplay
import CubicalSignatureWrittenHITExample
import CubicalFreeChosenCircleFamily
import CubicalFreeChosenCirclePoints

namespace NatCubical.Glue.Sections.SignatureBasedJExample

open BoundSides (CubeSub Dimension)
open SignatureIdentityCompiler SignatureSurface SignatureLexicalTypeClosure
open BasedIdentity
open FreeChosenCircle (Cube space)
open FreeChosenCirclePoints (emptyBox emptyAllowed)

private theorem imageBox_empty (alg : FreeChosenCircle.Algebra) (point : Cube 0) :
    FreeChosenCircle.imageBox alg (emptyBox space point) = emptyBox alg.space (FreeChosenCircle.observe alg point) := by
  apply Box.ext_components
  · exact Subsingleton.elim _ _
  · rfl
  · rfl
  · intro d sub active impossible
    exact (Extent.empty_elim impossible).elim

private theorem compose_empty_ne (point : Cube 0) :
    FreeChosenCircle.kan.compose (emptyBox space point) (emptyAllowed _ _) ≠ point := by
  let test := FreeChosenCirclePoints.Counting.algebra
  intro same
  have observed := congrArg (FreeChosenCircle.observe test) same
  rw [show FreeChosenCircle.kan.compose (emptyBox space point) (emptyAllowed _ _) =
    FreeChosenCircle.compose (emptyBox space point) (emptyAllowed _ _) from rfl,
    FreeChosenCircle.observe_compose] at observed
  have consistent := test.kan.compose_equal (imageBox_empty test point)
    (emptyAllowed space point) (emptyAllowed test.space (FreeChosenCircle.observe test point))
  have measured := consistent.symm.trans observed
  rw [FreeChosenCirclePoints.observe_code] at measured
  change FreeChosenCirclePoints.depthValue test (FreeChosenCirclePoints.code point + 1) =
    FreeChosenCirclePoints.depthValue test (FreeChosenCirclePoints.code point) at measured
  have counts := congrFun measured Fin.elim0
  rw [FreeChosenCirclePoints.Counting.depthValue_exact, FreeChosenCirclePoints.Counting.depthValue_exact] at counts
  omega

private def Γ : Context.{0} where
  At _ := PUnit
  restrict _ _ := PUnit.unit
  identity value := by cases value; rfl
  compose _ _ _ := rfl
  congruent := by intros; rfl

private def terminal {A : Presheaf.{1}} : Map A Russell.terminalContext :=
  ⟨fun _ => (), fun _ _ => rfl⟩

private noncomputable def ambient : Fibrant.{1,0} Γ := FreeChosenCircleFamily.type.reindex terminal

private noncomputable def start : Term Γ russellUniverse.{0} := Term.named ambient.classify

private noncomputable def binder : Binder Γ := .codes start.name

private noncomputable def body : Term binder.scope russellUniverse.{0} :=
  ⟨binder.forget.thenMap start.name, .substitute start.expr (.named binder.forget)⟩

private theorem family_eq : Russell.decodeFibrant body.name = ambient.reindex binder.forget := by
  change Russell.decodeFibrant (binder.forget.thenMap ambient.classify) = _
  exact ((⟨Russell.decoded, Russell.decodedKan⟩ : Fibrant.{1,0} russellUniverse.{0}).reindex_compose
    ambient.classify binder.forget).symm.trans
      (congrArg (fun type => type.reindex binder.forget) (Russell.decodeFibrant_classify ambient))

private noncomputable def capMap : Map Γ ambient.family.total where
  apply argument := ⟨argument, space.restrict FreeChosenCircle.point Fin.elim0⟩
  natural _argument sub := Sigma.ext rfl (heq_of_eq
    ((space.compose FreeChosenCircle.point Fin.elim0 sub).trans
      (congrArg (space.restrict FreeChosenCircle.point) (funext (fun dim => dim.elim0)))))

private noncomputable def expected := binder.refl.thenMap body.name

private theorem method_family : Russell.decodeFibrant expected = ambient :=
  (congrArg Russell.decodeFibrant (Map.equal_of_apply_eq (fun _ => rfl))).trans
    (Russell.decodeFibrant_classify ambient)

private noncomputable def method : MemberAt expected :=
  cast (congrArg SectionAt method_family.symm) ⟨Term.named capMap, fun _ => rfl⟩

private noncomputable def conversions : SignatureSurface.Host.{0} where
  lookup _ _ := none
  names _ _ _ := False
  lookup_exact _ _ _ := by simp
  converts := Eq
  decide _ _ := Classical.propDecidable _
  sound := id

private noncomputable abbrev host := SignatureWrittenHITExample.lexicalHost

private noncomputable def locals : SignatureCompleteSignature.Locals Γ :=
  [.core (.code start), .core (.member expected method)]

private theorem prepares :
    ∃ data, Binding.motive conversions binder body (.member expected method) = some data ∧
      data.1.code = body.name := by
  have reads : conversions.member (expected := expected) method = some method :=
    (conversions.member_eq_some method method).mpr ⟨rfl, rfl⟩
  unfold Binding.motive
  change ∃ data, (conversions.member (expected := expected) method).bind _ = _ ∧ _
  rw [reads]
  exact ⟨_, rfl, rfl⟩

open PrincipalMatching PrincipalMatching.DecodedConstructors

variable {J : SortCategory.{m,m}} {signature : InterleavedSignature J} {registry : HeadResolution.Registry signature}

def rawBeta : SignatureCompleteTerms.Raw registry :=
  .jBeta (.localVar 0) (.localVar 2) (.localVar 1)

def rawJ : SignatureCompleteTerms.Raw registry :=
  .j (.localVar 0) (.localVar 2) (.localVar 1) (.localVar 0) (.refl (.localVar 0))

theorem beta_checks :
    ∃ (motive : MotiveJudgement binder) (given : Expr motive.code) (atReflexivity : Expr motive.method),
      motive.code = body.name ∧ host.term Γ locals rawBeta = some (.core (Binding.beta motive given atReflexivity)) := by
  obtain ⟨⟨motive, given, base⟩, formed, code⟩ := prepares
  refine ⟨motive, given, base, code, ?_⟩
  simp only [rawBeta, host, SignatureWrittenHITExample.lexicalHost, SignatureCompleteSignature.fullHost,
    SignatureCompleteTerms.elaborate_beta, SignatureCompleteTerms.elaborate_local, locals, SignatureCompleteSignature.termAdapter,
    SignatureCompleteTerms.Adapter.extendBinder, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.map_cons, List.map_nil, Value.eraseCore, Value.weaken, SignatureLexical.weaken,
    Option.bind_eq_bind, Option.bind_some, SignatureNestedInfinitary.checkJBeta, Binding.fromPoint]
  change Option.map Value.core ((Binding.motive conversions binder body (.member expected method)).bind
    (fun data => some (Binding.beta data.1 data.2.1 data.2.2))) = _
  rw [formed]
  rfl

private theorem compared :
    conversions.conversion start.name start.name = some ⟨rfl⟩ := by
  obtain ⟨same, compared⟩ :=
    (conversions.conversion_exists start.name start.name).mpr (show conversions.converts start.name start.name from rfl)
  cases same
  exact compared

/-- The actual checked eliminator uses its endpoint and reflexivity proof
as the simultaneous based substitution. -/
theorem j_checks :
    ∃ (motive : MotiveJudgement binder) (result : SignatureBasedJReplay.KernelResult motive),
      host.term Γ locals rawJ = some (.core result.output) ∧
        result.arguments = Arguments.reflexivity binder := by
  obtain ⟨⟨motive, given, base⟩, formed, _⟩ := prepares
  let proof : Synthesized Γ :=
    .codePath (CodeIdentity.reflexive start.name) ⟨Term.named (CodeIdentity.refl start.name), fun _ => rfl⟩
  let applied := Binding.applyCode conversions start motive given base (.code start) proof
  have accepts : ∃ output, applied = some output := by
    simp only [applied, Binding.applyCode, proof, CodeIdentity.reflexive, Option.bind_eq_bind,
      compared, Option.bind_some, Option.pure_def]
    exact ⟨_, rfl⟩
  obtain ⟨output, read⟩ := accepts
  have reflects : Binding.fromPoint (.code start) = some binder := rfl
  have checked := (SignatureBasedJReplay.kernel_check_exact conversions (.code start) reflects motive
    given base (.code start) proof).trans read
  obtain ⟨compiled, kernelRead, agrees⟩ := Option.map_eq_some_iff.mp checked
  refine ⟨motive, compiled, ?_, SignatureBasedJReplay.kernel_reflexivity conversions (.code start)
    reflects motive given base rfl kernelRead⟩
  simp only [rawJ, host, SignatureWrittenHITExample.lexicalHost, SignatureCompleteSignature.fullHost,
    SignatureCompleteTerms.elaborate_j, SignatureCompleteTerms.elaborate_refl, SignatureCompleteTerms.elaborate_local,
    locals, SignatureCompleteSignature.termAdapter,
    SignatureCompleteTerms.Adapter.extendBinder, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.map_cons, List.map_nil, Value.eraseCore, Value.weaken, SignatureLexical.weaken,
    Option.bind_eq_bind, Option.bind_some, Option.map_some, SignatureNestedInfinitary.checkJ,
    Binding.binderView, Binding.reflectReflexivity, Binding.eliminate]
  change ((Binding.motive conversions binder body (.member expected method)).bind fun data =>
    Binding.applyCode conversions start data.1 data.2.1 data.2.2 (.code start) proof).map Value.core = _
  rw [formed]
  change applied.map Value.core = _
  rw [read, ← agrees]
  rfl

private theorem body_family :
    Russell.decodeFibrant body.name = FreeChosenCircleFamily.type.reindex (terminal (A := binder.scope)) :=
  family_eq.trans (FreeChosenCircleFamily.type.reindex_compose terminal binder.forget)

private noncomputable def projected {B : Context.{0}} {family : Fibrant.{1,0} B}
    (formed : family = FreeChosenCircleFamily.type.reindex terminal) :
    Map family.family.total space :=
  cast (congrArg (fun type : Fibrant.{1,0} B => Map type.family.total space) formed.symm)
    ((FreeChosenCircleFamily.type.family.reindexFamilyMap terminal).value.thenMap FreeChosenCircleFamily.unpack)

private theorem projected_composition_ne {B : Context.{0}} {family : Fibrant.{1,0} B}
    (formed : family = FreeChosenCircleFamily.type.reindex terminal)
    (box : Box family.family.projection 0) (empty : box.extent = Extent.formula (.bottom : Dimension 0))
    (allowed : Cofibrations.original.allows box.extent) :
    (projected formed).apply (family.kan.compose box allowed) ≠ (projected formed).apply box.cap := by
  subst family
  let project := FreeChosenCircleFamily.type.family.reindexFamilyMap (terminal (A := B))
  let original := project.mapBox box
  let plain := FreeChosenCircleFamily.unpackBox original
  have noSide : plain = emptyBox space plain.cap := by
    apply Box.ext_components
    · exact Subsingleton.elim _ _
    · exact empty
    · rfl
    · intro d sub active impossible
      exact (Extent.empty_elim impossible).elim
  intro same
  have packed := (FreeChosenCircleFamily.type.reindex_preserves terminal) box allowed
  have unwrapped := (congrArg FreeChosenCircleFamily.unpack.apply packed).trans
    (FreeChosenCircleFamily.unpack_compose original allowed)
  have selected : FreeChosenCircle.kan.compose plain allowed = plain.cap := unwrapped.symm.trans same
  have same' : FreeChosenCircle.kan.compose (emptyBox space plain.cap) (emptyAllowed _ _) = plain.cap :=
    (FreeChosenCircle.kan.compose_equal noSide allowed _).symm.trans selected
  exact compose_empty_ne plain.cap same'

private theorem endpoints_distinct (motive : MotiveJudgement binder)
    (fromBody : motive.code = body.name) (parameter : Γ.At 0) :
    (motive.elimination (Arguments.reflexivity binder)).apply parameter ≠ motive.method.apply parameter := by
  have formed : motive.family = FreeChosenCircleFamily.type.reindex terminal :=
    (congrArg Russell.decodeFibrant fromBody).trans body_family
  intro same
  exact projected_composition_ne formed (motive.decoded.motive.box (binder.refl.apply parameter)) rfl
    (Extent.empty_allowed 0) (congrArg (projected formed).apply same)

/-- The chosen computation of checked `Jβ` in the free chosen Circle gives
a genuine line with different endpoints. It cannot be a weakened point. -/
theorem beta_nondegenerate :
    ∃ (motive : MotiveJudgement binder) (given : Expr motive.code) (atReflexivity : Expr motive.method),
      host.term Γ locals rawBeta = some (.core (Binding.beta motive given atReflexivity)) ∧
      ∀ (parameter : Γ.At 0) (point : motive.family.family.total.At 0),
        motive.betaLineValue (motive.computation.apply parameter) ≠
          motive.family.family.total.restrict point CubeSub.weaken := by
  obtain ⟨motive, given, atReflexivity, fromBody, checked⟩ := beta_checks
  refine ⟨motive, given, atReflexivity, checked, ?_⟩
  intro parameter point degenerate
  obtain ⟨lower, upper⟩ := motive.computation_ends parameter
  rw [degenerate, restrict_weaken_close] at lower upper
  exact endpoints_distinct motive fromBody parameter (lower.symm.trans upper)


private theorem decoded_motive (motive : MotiveJudgement binder) (fromBody : motive.code = body.name) :
    motive.family = FreeChosenCircleFamily.type.reindex terminal :=
  (congrArg Russell.decodeFibrant fromBody).trans body_family

private noncomputable def observe (motive : MotiveJudgement binder) (fromBody : motive.code = body.name) :
    Map motive.family.family.total space :=
  projected (decoded_motive motive fromBody)

private theorem observed_computation_nondegenerate (motive : MotiveJudgement binder) (fromBody : motive.code = body.name)
    (expression : Expr motive.computation) (parameter : Γ.At 0) (point : space.At 0) :
    SignatureComputedBasedRows.computation motive (observe motive fromBody) expression parameter ≠
      space.restrict point CubeSub.weaken := by
  intro degenerate
  have lower := SignatureComputedBasedRows.computation_endpoint motive (observe motive fromBody) expression parameter false
  have upper := SignatureComputedBasedRows.computation_endpoint motive (observe motive fromBody) expression parameter true
  rw [degenerate, restrict_weaken_close] at lower upper
  exact projected_composition_ne (decoded_motive motive fromBody)
    (motive.decoded.motive.box (binder.refl.apply parameter)) rfl
    (Extent.empty_allowed 0) (lower.symm.trans upper)


section Assigned

open ProfileCompiler ProfileCompiler.Independent
open AppendConstruction.AdaptiveSequential
open DeclarativeRaw.Named (Names)
open OrdinalRawCompiler (Header Position Source ordinalNames)
open LedgerIteration ConstructorCharts ScheduledTarget
open SignatureComputedBasedRows

private abbrev exampleSorts := UnboundedProfile.sorts
private abbrev exampleChain := UnboundedProfile.chain

private def unused {A : Type} : Names Unit A where
  lookup _ := none
  denotes _ _ := False
  exact _ _ := by simp

private def sortNames : Names Unit exampleSorts.Obj where
  lookup _ := some ()
  denotes _ sort := () = sort
  exact _ _ := ⟨Option.some.inj, congrArg some⟩

private def header : Header Unit Unit Unit (ULift Nat) 1 where
  names := ordinalNames 1
  declarations _ := .result unused (.literal () 1)

private def layout : Source (J := exampleSorts) header where
  arguments _ := .empty
  indexCount := 0
  indexed index := index.down.elim0
  cellCount := 0
  cells index := index.down.elim0

private def run := layout.compile exampleChain sortNames
  (inferInstanceAs (DecidableEq Unit)) (fun _ _ => inferInstanceAs (DecidableEq Unit))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem source_accepts : run.isSome := by decide

def rawAccepted := run.get source_accepts

private abbrev op : rawAccepted.headers.signature.Operation := ⟨ULift.up (0 : Fin 1), PUnit.unit⟩

private def namedOp : rawAccepted.headers.names.Reference ((ULift.up 0 : ULift Nat), ([] : List Unit)) :=
  ⟨op, (rawAccepted.headers.names.exact _ _).mp rfl⟩

private def sourceDiagram : Diagram exampleSorts where
  carrier _ := space
  arrow _ := Map.identityMap space
  identity _ := rfl
  compose _ _ _ := rfl

private def bareSeed : rawAccepted.Rows sourceDiagram where
  Row _ := PEmpty
  input row _ := row.elim
  output row := row.elim

private def parameters : Unit → Γ.At 0 := fun _ => PUnit.unit
private def inputs : Unit → (rawAccepted.headers.signature.head op).inputs.scope.Env sourceDiagram :=
  fun _ slot => slot.elim

noncomputable def installed (motive : MotiveJudgement binder) (fromBody : motive.code = body.name)
    (expression : Expr motive.computation) : rawAccepted.Rows sourceDiagram :=
  computationSeed rawAccepted bareSeed namedOp inputs motive (observe motive fromBody) parameters rfl expression

noncomputable def installedRow (motive : MotiveJudgement binder) (fromBody : motive.code = body.name)
    (expression : Expr motive.computation) :
    (rawAccepted.freeRows (installed motive fromBody expression)).Row op :=
  computationRow rawAccepted bareSeed namedOp inputs motive (observe motive fromBody) parameters rfl expression ()

theorem installed_line_exact (motive : MotiveJudgement binder) (fromBody : motive.code = body.name)
    (expression : Expr motive.computation) :
    let seed := installed motive fromBody expression
    (rawAccepted.freeRows seed).output (installedRow motive fromBody expression) =
      ((rawAccepted.unit seed).component ()).apply ((observe motive fromBody).apply (motive.decoded.motive.beta PUnit.unit)) :=
  computationRow_exact rawAccepted bareSeed namedOp inputs motive (observe motive fromBody) parameters rfl expression ()

theorem installed_line_faces (motive : MotiveJudgement binder) (fromBody : motive.code = body.name)
    (expression : Expr motive.computation) (side : Bool) :
    let seed := installed motive fromBody expression
    ((rawAccepted.Free seed).carrier ()).restrict
      ((rawAccepted.freeRows seed).output (installedRow motive fromBody expression)) (CubeSub.close side) =
      ((rawAccepted.unit seed).component ()).apply
        (if side then (observe motive fromBody).apply (motive.method.apply PUnit.unit)
          else (observe motive fromBody).apply ((motive.elimination (Arguments.reflexivity binder)).apply PUnit.unit)) :=
  computationRow_faces rawAccepted bareSeed namedOp inputs motive (observe motive fromBody) parameters rfl expression () side

private theorem onlyOp (operation : rawAccepted.headers.signature.Operation) : operation = op := by
  rcases operation with ⟨⟨⟨index, bound⟩⟩, choice⟩
  have zero : index = 0 := by omega
  subst index
  cases choice
  rfl

private theorem installed_single_row (motive : MotiveJudgement binder) (fromBody : motive.code = body.name)
    (expression : Expr motive.computation) (operation : rawAccepted.headers.signature.Operation) :
    Subsingleton ((installed motive fromBody expression).Row operation) := by
  rw [onlyOp operation]
  constructor
  intro first last
  rcases first with empty | ⟨⟨⟩, agrees⟩
  · exact empty.elim
  rcases last with empty | ⟨⟨⟩, agrees⟩
  · exact empty.elim
  rfl

private theorem installed_full (motive : MotiveJudgement binder) (fromBody : motive.code = body.name)
    (expression : Expr motive.computation) : rawAccepted.Models (installed motive fromBody expression) := by
  let seed := installed motive fromBody expression
  constructor
  · refine ⟨?_, ?_, ?_⟩
    · intro operation first last _
      exact congrArg (seed.output (op := operation)) ((installed_single_row motive fromBody expression operation).allEq first last)
    · intro operation supplied _
      have selected := onlyOp operation
      subst operation
      exact ⟨assignedRow rawAccepted bareSeed op inputs
        (fun _ => computation motive (observe motive fromBody) expression (parameters ())) (), fun slot => slot.elim⟩
    · intro operation _ check
      have selected := onlyOp operation
      subst operation
      exact check.elim
  · intro i d law output
    cases law with
    | index address => exact address.val.down.elim0
    | endpoint cell _ => exact cell.down.elim0

private theorem installed_separated (motive : MotiveJudgement binder) (fromBody : motive.code = body.name)
    (expression : Expr motive.computation) : RowImage.Separated (installed motive fromBody expression) := by
  intro operation first last _
  exact (installed_single_row motive fromBody expression operation).allEq first last

/-- The actual canonical row of the relative free model retains the entire
chosen cube. A strict map back to the original algebra detects any
hypothetical degeneracy of that row. -/
theorem installed_nondegenerate (motive : MotiveJudgement binder) (fromBody : motive.code = body.name)
    (expression : Expr motive.computation)
    (point : ((rawAccepted.Free (installed motive fromBody expression)).carrier ()).At 0) :
    let seed := installed motive fromBody expression
    (rawAccepted.freeRows seed).output (installedRow motive fromBody expression) ≠
      ((rawAccepted.Free seed).carrier ()).restrict point CubeSub.weaken := by
  let seed := installed motive fromBody expression
  let identity : RowImage.Strict seed seed := ⟨RowImage.identity sourceDiagram, ⟨id, fun _ _ => rfl, fun _ => rfl⟩⟩
  obtain ⟨retract, factors, _⟩ :=
    rawAccepted.free_strict_initial seed seed (installed_full motive fromBody expression)
      (installed_separated motive fromBody expression) identity
  let unit := (rawAccepted.unit seed).component ()
  let back := retract.1.component ()
  have roundtrip (cube : space.At 1) : back.apply (unit.apply cube) = cube :=
    congrArg (fun strict : RowImage.Strict seed seed => (strict.1.component ()).apply cube) factors
  change (rawAccepted.freeRows seed).output (installedRow motive fromBody expression) ≠
    ((rawAccepted.Free seed).carrier ()).restrict point CubeSub.weaken
  intro degenerate
  have image := congrArg back.apply ((installed_line_exact motive fromBody expression).symm.trans degenerate)
  rw [roundtrip, ← back.natural] at image
  have checked := SignatureComputedBasedRows.computation_exact motive (observe motive fromBody) expression (parameters ())
  exact observed_computation_nondegenerate motive fromBody expression PUnit.unit (back.apply point) (checked.trans image)


/-- The complete lexical checker selects the computation expression installed
as a nondegenerate row of the actual relative free model. -/
theorem checked_beta_canonical :
    ∃ (motive : MotiveJudgement binder) (given : Expr motive.code) (atReflexivity : Expr motive.method)
      (fromBody : motive.code = body.name),
      host.term Γ locals rawBeta = some (.core (Binding.beta motive given atReflexivity)) ∧
      let expression := Expr.computation motive given atReflexivity
      let seed := installed motive fromBody expression
      ∀ point : ((rawAccepted.Free seed).carrier ()).At 0,
        (rawAccepted.freeRows seed).output (installedRow motive fromBody expression) ≠
          ((rawAccepted.Free seed).carrier ()).restrict point CubeSub.weaken := by
  obtain ⟨motive, given, atReflexivity, fromBody, checked⟩ := beta_checks
  exact ⟨motive, given, atReflexivity, fromBody, checked,
    installed_nondegenerate motive fromBody (.computation motive given atReflexivity)⟩

end Assigned
end NatCubical.Glue.Sections.SignatureBasedJExample
