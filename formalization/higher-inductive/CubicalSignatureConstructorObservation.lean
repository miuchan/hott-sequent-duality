import CubicalSignatureConstructorResultProgram
import CubicalSignatureDependentResultRealization
import CubicalSignatureGeneratedProfiles
import CubicalSignatureIntrinsicBoundaries

namespace NatCubical.Glue.Sections.SignatureConstructorObservation

open PrincipalMatching PrincipalMatching.DecodedConstructors
open SignatureIdentityCompiler (Context)
open SignatureSurface (Host MemberAt Synthesized)
open SignatureUnifiedSurface (ResultName InfinitaryEnvironment LocalCompiler)
open LedgerIteration
open BoundSides (CubeSub)

universe m

noncomputable section

section Member

variable {A : Presheaf.{m}} {Γ : Context.{m}}
  (identity : Host.{m}) (code : Map Γ russellUniverse.{m})
  (projection : Map (Russell.decodeFibrant code).family.total A)

/-- Read an actual decoded member through its chosen native projection
    after the original host checks the requested result code. -/
def memberAt (entry : Γ.At d) : Synthesized Γ → Option (A.At d)
  | .member _ member =>
    (identity.member (expected := code) member).map fun converted =>
      projection.apply (converted.term.name.apply entry)
  | .code _ | .codePath _ _ => none

def MemberReads (entry : Γ.At d) : Synthesized Γ → A.At d → Prop
  | .member actual member, out =>
    ∃ admitted : identity.converts actual code,
      let converted : MemberAt code := identity.sound admitted ▸ member
      projection.apply (converted.term.name.apply entry) = out
  | .code _, _ | .codePath _ _, _ => False

theorem member_at_iff (entry : Γ.At d) (source : Synthesized Γ) (out : A.At d) :
    memberAt identity code projection entry source = some out ↔
      MemberReads identity code projection entry source out := by
  cases source with
  | code _ => simp [memberAt, MemberReads]
  | codePath _ _ => simp [memberAt, MemberReads]
  | member actual member =>
    simp only [memberAt, MemberReads, Option.map_eq_some_iff]
    constructor
    · rintro ⟨converted, found, exactValue⟩
      obtain ⟨admitted, rfl⟩ := (identity.member_eq_some member converted).mp found
      exact ⟨admitted, exactValue⟩
    · rintro ⟨admitted, exactValue⟩
      exact ⟨identity.sound admitted ▸ member, (identity.member_eq_some _ _).mpr ⟨admitted, rfl⟩, exactValue⟩

theorem member_at_restrict (entry : Γ.At d) (source : Synthesized Γ) (out : A.At d)
    (reads : memberAt identity code projection entry source = some out) (sub : CubeSub d e) :
    memberAt identity code projection (Γ.restrict entry sub) source = some (A.restrict out sub) := by
  cases source with
  | code _ => cases reads
  | codePath _ _ => cases reads
  | member actual member =>
    obtain ⟨admitted, atPoint⟩ := (member_at_iff identity code projection entry (.member actual member) out).mp reads
    let converted : MemberAt code := identity.sound admitted ▸ member
    apply (member_at_iff identity code projection _ _ _).mpr
    exact ⟨admitted, ((converted.term.name.thenMap projection).natural entry sub).symm.trans
      (congrArg (fun value => A.restrict value sub) atPoint)⟩

end Member

section Code

variable {A : Presheaf.{m}} (encode : Map A russellUniverse.{m})
  (faithful : ∀ d, Function.Injective (@encode.apply d))

private def invertCode {d : Nat} (raw : (russellUniverse.{m}).At d) : Option (A.At d) := by
  classical
  exact if present : ∃ value : A.At d, encode.apply value = raw then some (Classical.choose present) else none

include faithful in
private theorem invert_code_iff {d : Nat} (raw : (russellUniverse.{m}).At d) (value : A.At d) :
    invertCode encode raw = some value ↔ encode.apply value = raw := by
  unfold invertCode
  split
  · rename_i present
    exact ⟨fun found => (congrArg encode.apply (Option.some.inj found).symm).trans (Classical.choose_spec present),
      fun accepted => congrArg some (faithful d ((Classical.choose_spec present).trans accepted.symm))⟩
  · rename_i absent
    constructor
    · intro impossible
      cases impossible
    · intro found
      exact (absent ⟨value, found⟩).elim

end Code

/-- Realize a sort by its native carrier with a chosen constant
    fibrant family, or by a faithful interpretation as universe codes. -/
inductive Chart (A : Presheaf.{m}) : Type (m+2) where
  | member (kan : Kan Cofibrations.original (SignatureInferredResultRealization.terminal A))
  | code (encode : Map A russellUniverse.{m}) (faithful : ∀ d, Function.Injective (@encode.apply d))

namespace Chart

variable {A : Presheaf.{m}} {Γ : Context.{m}} (chart : Chart A) (identity : Host.{m})

def resultName {cube : Nat} (parameter : Map Γ (representable cube)) : ResultName Γ A cube :=
  match chart with
  | .member kan => SignatureInferredResultRealization.resultName kan parameter
  | .code encode _ => .code parameter encode

def read (entry : Γ.At d) (source : Synthesized Γ) : Option (A.At d) :=
  match chart, source with
  | .member kan, source =>
    memberAt identity (SignatureInferredResultRealization.code kan Γ)
      (SignatureInferredResultRealization.projection kan Γ) entry source
  | .code encode _, Synthesized.code named => invertCode encode (named.name.apply entry)
  | .code _ _, _ => none

def Observes (entry : Γ.At d) (source : Synthesized Γ) (out : A.At d) : Prop :=
  match chart, source with
  | .member kan, source =>
    MemberReads identity (SignatureInferredResultRealization.code kan Γ)
      (SignatureInferredResultRealization.projection kan Γ) entry source out
  | .code encode _, Synthesized.code named => encode.apply out = named.name.apply entry
  | .code _ _, _ => False

theorem read_exact (entry : Γ.At d) (source : Synthesized Γ) (out : A.At d) :
    chart.read identity entry source = some out ↔ chart.Observes identity entry source out := by
  cases chart with
  | member kan => exact member_at_iff _ _ _ _ _ _
  | code encode faithful =>
    cases source with
    | code named => exact invert_code_iff encode faithful (named.name.apply entry) out
    | member _ _ => simp [read, Observes]
    | codePath _ _ => simp [read, Observes]

theorem read_restrict (entry : Γ.At d) (source : Synthesized Γ) (out : A.At d)
    (reads : chart.read identity entry source = some out) (sub : CubeSub d e) :
    chart.read identity (Γ.restrict entry sub) source = some (A.restrict out sub) := by
  cases chart with
  | member kan => exact member_at_restrict _ _ _ _ _ _ reads sub
  | code encode faithful =>
    cases source with
    | member _ _ => cases reads
    | codePath _ _ => cases reads
    | code named =>
      have observed := (invert_code_iff encode faithful (named.name.apply entry) out).mp reads
      exact (invert_code_iff encode faithful _ _).mpr ((encode.natural out sub).symm.trans
        ((congrArg (fun cube => (russellUniverse.{m}).restrict cube sub) observed).trans (named.name.natural entry sub)))

variable (reflects : ∀ code : Map Γ russellUniverse.{m}, identity.converts code code)
  {cube : Nat} (parameter : Map Γ (representable cube))

include reflects in
/-- Naming a constructor result and then reading it samples that
    same actual cube at the selected incoming parameter. -/
theorem read_result (entry : Γ.At d) (value : A.At cube) :
    chart.read identity entry ((chart.resultName parameter).read value) =
      some ((nameMap value).apply (parameter.apply entry)) := by
  cases chart with
  | code encode faithful =>
    exact (invert_code_iff encode faithful _ _).mpr rfl
  | member kan =>
    rw [resultName, SignatureInferredResultRealization.resultName_exact]
    let encoded := SignatureInferredResultRealization.name kan (parameter.thenMap (nameMap value))
    apply (read_exact (.member kan) identity entry _ _).mpr
    exact ⟨reflects _, congrArg (fun map : Map Γ A => map.apply entry)
      (SignatureInferredResultRealization.forget_name kan (parameter.thenMap (nameMap value)))⟩

include reflects in
theorem read_result_generic (entry : Γ.At cube) (atCube : parameter.apply entry = genericCube cube) (value : A.At cube) :
    chart.read identity entry ((chart.resultName parameter).read value) = some value := by
  rw [read_result chart identity reflects parameter entry value, atCube, nameMap_generic]

include reflects in
theorem read_result_signed (entry : Γ.At cube) (atCube : parameter.apply entry = genericCube cube)
    (value : A.At cube) (sub : CubeSub cube d) :
    chart.read identity (Γ.restrict entry sub) ((chart.resultName parameter).read value) =
      some (A.restrict value sub) :=
  chart.read_restrict identity entry _ value (chart.read_result_generic identity reflects parameter entry atCube value) sub


/-- Recover the actual carrier cube directly from an executed
    constructor result program at its chosen result code. -/
def decodeOutput (value : A.At cube) :
    (ResultName.outputContext ((chart.resultName parameter).read value)).At d → Option (A.At d) := by
  cases chart with
  | code encode _ => exact invertCode encode
  | member kan => exact fun named => some ((SignatureInferredResultRealization.projection kan Γ).apply named)

theorem decode_result_output (value : A.At cube) (entry : Γ.At d) :
    chart.decodeOutput parameter value ((ResultName.outputName ((chart.resultName parameter).read value)).apply entry) =
      some ((nameMap value).apply (parameter.apply entry)) := by
  cases chart with
  | code encode faithful =>
    exact (invert_code_iff encode faithful _ _).mpr rfl
  | member kan =>
    let named := parameter.thenMap (nameMap value)
    have read := SignatureInferredResultRealization.forget_name kan named
    exact congrArg some (congrArg (fun map : Map Γ A => map.apply entry) read)

theorem decode_executed_restriction (value : A.At cube) (entry : Γ.At cube)
    (generic : parameter.apply entry = genericCube cube) (sub : CubeSub cube d) :
    let result := chart.resultName parameter
    let output := (result.expression value).compile.code.execute
    chart.decodeOutput parameter value ((ResultName.outputContext (result.read value)).restrict (output.apply entry) sub) =
      some (A.restrict value sub) := by
  dsimp only
  rw [ResultName.execute_signed]
  refine (chart.decode_result_output parameter value (Γ.restrict entry sub)).trans ?_
  let named := parameter.thenMap (nameMap value)
  have original : named.apply entry = value :=
    (congrArg (nameMap value).apply generic).trans (nameMap_generic value)
  exact congrArg some ((named.natural entry sub).symm.trans (congrArg (fun point => A.restrict point sub) original))

end Chart

section Model

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {signature : InterleavedSignature J}
  {domains : Signature.Domains signature.lower} {X : Diagram.{m,m,m} J}
  (rows : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (signature.lower.profile C) X)

open InfinitaryOperands (Host Inputs)

/-- The remaining choices are actual model realizations and the scope's
    contextual parameters. A missing parameter yields no operand. -/
structure Configuration (signature : InterleavedSignature J) (X : Diagram.{m,m,m} J) where
  chart : ∀ i, Chart (X.carrier i)
  point : ∀ (Γ : Context.{m}) (_sort : J.Obj) (degree : Nat), Option (Γ.At degree)
  parameters : ∀ (Γ : Context.{m}) (operation : signature.lower.Operation),
    Map Γ (representable (signature.lower.head operation).cube)

variable (config : Configuration signature X) (localCompiler : LocalCompiler.{m})
  (full : FullTarget rows (domains.templates C))

/-- Build the actual infinitary lexical environment. Its admitted
    rows come from the checked argument fibres of the full model. -/
def environment : InfinitaryEnvironment.{m,m} domains rows where
  localCompiler := localCompiler
  host Γ := {
    read := fun {i d} value => (config.point Γ i d).bind fun point => (config.chart i).read localCompiler.identity point value
    operand := fun {i d} value actual =>
      ∃ point, config.point Γ i d = some point ∧ (config.chart i).Observes localCompiler.identity point value actual
    read_exact := fun {i d} value actual => by
      rw [Option.bind_eq_some_iff]
      exact exists_congr fun point => and_congr_right fun _ => (config.chart i).read_exact _ point value actual
    row := fun op env admitted =>
      let existsAt := (domains.argument_fibres_iff_rows C rows full op env).mp admitted
      ⟨Classical.choose existsAt, Classical.choose_spec existsAt⟩ }
  result Γ op := (config.chart (signature.lower.head op).sort).resultName (config.parameters Γ op)

variable {Γ : Context.{m}}
  (reflects : ∀ code : Map Γ russellUniverse.{m}, localCompiler.identity.converts code code)
  (op : signature.lower.Operation)

include reflects in
theorem read_result_at {d : Nat}
    (point : Γ.At d) (chosen : config.point Γ (signature.lower.head op).sort d = some point)
    (value : (X.carrier (signature.lower.head op).sort).At (signature.lower.head op).cube) :
    ((environment rows config localCompiler full).host Γ).read
      (i := (signature.lower.head op).sort) (d := d) (((environment rows config localCompiler full).result Γ op).read value) =
        some ((nameMap value).apply ((config.parameters Γ op).apply point)) := by
  change ((config.point Γ _ d).bind fun entry => (config.chart _).read localCompiler.identity entry
    (((config.chart _).resultName (config.parameters Γ op)).read value)) = _
  rw [chosen, Option.bind_some]
  exact (config.chart (signature.lower.head op).sort).read_result localCompiler.identity reflects
    (config.parameters Γ op) point value

include reflects in
/-- An actual row read at its generic cubical parameter returns the
    original model cube by the same host used for constructor operands. -/
theorem read_row_exact (entry : Γ.At (signature.lower.head op).cube)
    (chosen : config.point Γ (signature.lower.head op).sort (signature.lower.head op).cube = some entry)
    (atCube : (config.parameters Γ op).apply entry = genericCube (signature.lower.head op).cube)
    (row : rows.Row op) :
    ((environment rows config localCompiler full).host Γ).read
      (i := (signature.lower.head op).sort) (d := (signature.lower.head op).cube)
      (((environment rows config localCompiler full).result Γ op).read (rows.output row)) =
        some (rows.output row) := by
  exact (read_result_at rows config localCompiler full reflects op entry chosen (rows.output row)).trans
    (congrArg some ((congrArg (nameMap (rows.output row)).apply atCube).trans (nameMap_generic (rows.output row))))

include reflects in
/-- This is the real constructor-result compatibility field needed by
    the boundary interpretation theorem, obtained without any row
    output or constructor equation as an additional premise. -/
theorem constructor_result_compatible
    (generic : ∀ operation : signature.lower.Operation,
      ∃ entry : Γ.At (signature.lower.head operation).cube,
        config.point Γ (signature.lower.head operation).sort (signature.lower.head operation).cube = some entry ∧
        (config.parameters Γ operation).apply entry = genericCube (signature.lower.head operation).cube) :
    ∀ (operation : signature.lower.Operation) (row : rows.Row operation),
      ((environment rows config localCompiler full).host Γ).operand
        (((environment rows config localCompiler full).result Γ operation).read (rows.output row)) (rows.output row) := by
  intro operation row
  obtain ⟨entry, chosen, atCube⟩ := generic operation
  exact (((environment rows config localCompiler full).host Γ).read_exact _ _).mp
    (read_row_exact rows config localCompiler full reflects operation entry chosen atCube row)

include reflects in
theorem read_row_signed {d : Nat} (entry : Γ.At (signature.lower.head op).cube)
    (sub : CubeSub (signature.lower.head op).cube d)
    (chosen : config.point Γ (signature.lower.head op).sort d = some (Γ.restrict entry sub))
    (atCube : (config.parameters Γ op).apply entry = genericCube (signature.lower.head op).cube)
    (row : rows.Row op) :
    ((environment rows config localCompiler full).host Γ).read
      (i := (signature.lower.head op).sort) (d := d)
      (((environment rows config localCompiler full).result Γ op).read (rows.output row)) =
        some ((X.carrier (signature.lower.head op).sort).restrict (rows.output row) sub) := by
  change ((config.point Γ _ d).bind fun point => (config.chart _).read localCompiler.identity point
    (((config.chart _).resultName (config.parameters Γ op)).read (rows.output row))) = _
  rw [chosen, Option.bind_some]
  exact (config.chart (signature.lower.head op).sort).read_result_signed localCompiler.identity reflects
    (config.parameters Γ op) entry atCube (rows.output row) sub

end Model


section Indexed

variable {J : SortCategory.{m,m}} {X : Diagram.{m,m,m} J}
  {Γ : Context.{m}} {sort : J.Obj}

/-- A varying member chart is determined by an actual diagram arrow,
    its chosen relative Kan operation, and the index read in the context. -/
structure IndexedChart (X : Diagram.{m,m,m} J) (Γ : Context.{m}) (sort : J.Obj) where
  base : J.Obj
  arrow : J.Hom sort base
  kan : Kan Cofibrations.original (X.arrow arrow)
  index : Map Γ (X.carrier base)

namespace IndexedChart

open SignatureDependentResultRealization (code projection read_over name read_name)

variable (chart : IndexedChart X Γ sort) (identity : Host.{m})

def readAt (point : Γ.At d) : Synthesized Γ → Option ((X.carrier sort).At d) :=
  memberAt identity (code chart.kan chart.index) (projection chart.kan chart.index).value point

def Observes (point : Γ.At d) : Synthesized Γ → (X.carrier sort).At d → Prop :=
  MemberReads identity (code chart.kan chart.index) (projection chart.kan chart.index).value point

theorem read_at_iff (point : Γ.At d) (source : Synthesized Γ) (value : (X.carrier sort).At d) :
    chart.readAt identity point source = some value ↔ chart.Observes identity point source value :=
  member_at_iff _ _ _ _ _ _

theorem at_index (point : Γ.At d) (source : Synthesized Γ) (value : (X.carrier sort).At d)
    (observed : chart.readAt identity point source = some value) :
    (X.arrow chart.arrow).apply value = chart.index.apply point := by
  cases source with
  | code _ => cases observed
  | codePath _ _ => cases observed
  | member actual member =>
    obtain ⟨admitted, seen⟩ := (chart.read_at_iff identity point (.member actual member) value).mp observed
    let converted : MemberAt (code chart.kan chart.index) := identity.sound admitted ▸ member
    exact (congrArg (X.arrow chart.arrow).apply seen.symm).trans
      (congrArg (fun map => map.apply point) (read_over chart.kan chart.index converted))

variable {cube : Nat} (parameter : Map Γ (representable cube)) (value : (X.carrier sort).At cube)

private abbrev chosenValue := parameter.thenMap (nameMap value)

def nameResult (atIndex : (chosenValue parameter value).thenMap (X.arrow chart.arrow) = chart.index) : Synthesized Γ :=
  .member (code chart.kan chart.index) (name chart.kan chart.index (chosenValue parameter value) atIndex)

theorem read_named (point : Γ.At d)
    (atIndex : (chosenValue parameter value).thenMap (X.arrow chart.arrow) = chart.index)
    (reflects : identity.converts (code chart.kan chart.index) (code chart.kan chart.index)) :
    chart.readAt identity point (chart.nameResult parameter value atIndex) =
      some ((chosenValue parameter value).apply point) := by
  apply (chart.read_at_iff identity point _ _).mpr
  exact ⟨reflects, congrArg (fun map : Map Γ (X.carrier sort) => map.apply point)
    (read_name chart.kan chart.index (chosenValue parameter value) atIndex)⟩

theorem read_named_generic (point : Γ.At cube) (generic : parameter.apply point = genericCube cube)
    (atIndex : (chosenValue parameter value).thenMap (X.arrow chart.arrow) = chart.index)
    (reflects : identity.converts (code chart.kan chart.index) (code chart.kan chart.index)) :
    chart.readAt identity point (chart.nameResult parameter value atIndex) = some value := by
  exact (chart.read_named identity parameter value point atIndex reflects).trans
    (congrArg some ((congrArg (nameMap value).apply generic).trans (nameMap_generic value)))

theorem read_named_signed (point : Γ.At cube) (generic : parameter.apply point = genericCube cube)
    (atIndex : (chosenValue parameter value).thenMap (X.arrow chart.arrow) = chart.index)
    (reflects : identity.converts (code chart.kan chart.index) (code chart.kan chart.index))
    (substitution : CubeSub cube d) :
    chart.readAt identity (Γ.restrict point substitution) (chart.nameResult parameter value atIndex) =
      some ((X.carrier sort).restrict value substitution) :=
  member_at_restrict _ _ _ point _ value (chart.read_named_generic identity parameter value point generic atIndex reflects) substitution

end IndexedChart

/-- Derive the varying result chart from the actual constructor
    value and its structural index projection. -/
def indexedOutput {base : J.Obj} (arrow : J.Hom sort base) (kan : Kan Cofibrations.original (X.arrow arrow))
    {cube : Nat} (parameter : Map Γ (representable cube)) (value : (X.carrier sort).At cube) :
    IndexedChart X Γ sort :=
  ⟨base, arrow, kan, (parameter.thenMap (nameMap value)).thenMap (X.arrow arrow)⟩

end Indexed

section IndexedOperands

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {signature : InterleavedSignature J}
  {domains : Signature.Domains signature.lower} {X : Diagram.{m,m,m} J}
  {rows : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (signature.lower.profile C) X}
  (regular : InfinitaryEnvironment.{m,m} domains rows)
  (point : ∀ Γ : Context.{m}, J.Obj → (d : Nat) → Option (Γ.At d))
  (indexed : ∀ (Γ : Context.{m}) (sort : J.Obj), Option (IndexedChart X Γ sort))

/-- Permit dependent member operands in the actual constructor checker.
    Successful ordinary observations still have priority. -/
def withIndexedOperands : InfinitaryEnvironment.{m,m} domains rows :=
  { regular with host := fun Γ =>
    { regular.host Γ with
      read := fun {i d} source => ((regular.host Γ).read (i := i) (d := d) source).orElse fun _ =>
        (indexed Γ i).bind fun chart => (point Γ i d).bind fun parameter =>
          chart.readAt regular.localCompiler.identity parameter source
      operand := fun {i d} source value =>
        (regular.host Γ).operand source value ∨
          ((regular.host Γ).read (i := i) (d := d) source = none ∧
            ∃ chart parameter, indexed Γ i = some chart ∧ point Γ i d = some parameter ∧
              chart.Observes regular.localCompiler.identity parameter source value)
      read_exact := fun {i d} source value => by
        have primary := (regular.host Γ).read_exact (i := i) (d := d) source value
        cases inspected : (regular.host Γ).read (i := i) (d := d) source with
        | none =>
          simp only [Option.orElse_none, true_and]
          rw [inspected] at primary
          have notPrimary : ¬ (regular.host Γ).operand source value := fun observed => by
            cases primary.mpr observed
          simp only [notPrimary, false_or, Option.bind_eq_some_iff, IndexedChart.read_at_iff]
          constructor
          · rintro ⟨chart, chosen, parameter, read, agrees⟩
            exact ⟨chart, parameter, chosen, read, agrees⟩
          · rintro ⟨chart, parameter, chosen, read, agrees⟩
            exact ⟨chart, chosen, parameter, read, agrees⟩
        | some ordinary =>
          simp only [Option.orElse_some, reduceCtorEq, false_and, or_false]
          exact (inspected ▸ primary) } }


theorem indexed_preserves_read {Γ : Context.{m}} {sort : J.Obj} {d : Nat} (source : Synthesized Γ)
    (value : (X.carrier sort).At d) (accepted : (regular.host Γ).read (i := sort) (d := d) source = some value) :
    ((withIndexedOperands regular point indexed).host Γ).read (i := sort) (d := d) source = some value := by
  change ((regular.host Γ).read source).orElse _ = _
  rw [accepted, Option.orElse_some]

variable {Γ : Context.{m}} {sort : J.Obj} {cube : Nat}
  (parameter : Map Γ (representable cube)) (value : (X.carrier sort).At cube)
  {base : J.Obj} (arrow : J.Hom sort base) (kan : Kan Cofibrations.original (X.arrow arrow))

/-- A varying result named from a genuine model cube is a constructor
    operand at exactly that cube in the extended environment. -/
theorem read_indexed_result
    (entry : Γ.At cube) (generic : parameter.apply entry = genericCube cube)
    (chosen : indexed Γ sort = some (indexedOutput arrow kan parameter value))
    (atEntry : point Γ sort cube = some entry)
    (reflexive : regular.localCompiler.identity.converts
      (SignatureDependentResultRealization.code kan (indexedOutput arrow kan parameter value).index)
      (SignatureDependentResultRealization.code kan (indexedOutput arrow kan parameter value).index))
    (missing : (regular.host Γ).read (i := sort) (d := cube)
      ((indexedOutput arrow kan parameter value).nameResult parameter value rfl) = none) :
    ((withIndexedOperands regular point indexed).host Γ).read (i := sort) (d := cube)
      ((indexedOutput arrow kan parameter value).nameResult parameter value rfl) = some value := by
  change ((regular.host Γ).read _).orElse (fun _ => (indexed Γ sort).bind fun chart =>
      (point Γ sort cube).bind fun entry => chart.readAt regular.localCompiler.identity entry _) = _
  rw [missing, Option.orElse_none, chosen, Option.bind_some, atEntry, Option.bind_some]
  exact (indexedOutput arrow kan parameter value).read_named_generic regular.localCompiler.identity
    parameter value entry generic rfl reflexive

end IndexedOperands



section OperandFibres

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {signature : InterleavedSignature J}
  {domains : Signature.Domains signature.lower} {X : Diagram.{m,m,m} J}
  {rows : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (signature.lower.profile C) X}
  (interpreted : InfinitaryEnvironment.{m,m} domains rows) (full : FullTarget rows (domains.templates C))
  {Γ : Context.{m}} (operation : signature.lower.Operation)

set_option hygiene false in
local notation "ArgumentSlot" => (signature.lower.head operation).inputs.scope.Variable

include full in
/-- Once all actual operands read at their typed slots, the generated
    fibre tests hold exactly when a model row reads those same terms
    at every input. This also applies to the indexed operand extension. -/
theorem observed_operands_iff
    (operands : ArgumentSlot → Synthesized Γ)
    (values : (signature.lower.head operation).inputs.scope.Env X)
    (reads : ∀ slot : ArgumentSlot, (interpreted.host Γ).read
      (i := (signature.lower.head operation).inputs.scope.sort slot)
      (d := (signature.lower.head operation).inputs.scope.cube slot) (operands slot) = some (values slot)) :
    (domains.context operation).Valid rows values ↔
      ∃ row : rows.Row operation, ∀ slot : ArgumentSlot,
        (interpreted.host Γ).operand (operands slot) (rows.input row slot) := by
  rw [domains.argument_fibres_iff_rows C rows full operation values]
  constructor
  · rintro ⟨row, exactInputs⟩
    refine ⟨row, fun slot => ((interpreted.host Γ).read_exact _ _).mp ?_⟩
    exact (reads slot).trans (congrArg some (exactInputs slot).symm)
  · rintro ⟨row, observed⟩
    exact ⟨row, fun slot => Option.some.inj ((((interpreted.host Γ).read_exact _ _).mpr
      (observed slot)).symm.trans (reads slot))⟩

end OperandFibres

section SourceProfile

open PrincipalMatching.DecodedConstructors.ProfileCompiler
open DeclarativeRaw.Named (Names)
open GeneratedProfiles (Source)
open SignatureLexicalBoundaryLowering (Denotes)

universe v

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token SortRoot Root RootLabel : Type m} {Boundary : Type v}
  (source : Source SortLabel VarLabel Token SortRoot Root RootLabel Boundary J)
  (header : Table.Checked source.sortDeclarations.names source.table)
  {domains : Signature.Domains header.interleaved.lower} {X : Diagram.{m,m,m} J}
  (rows : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (header.interleaved.lower.profile C) X)
  (config : Configuration header.interleaved X) (localCompiler : LocalCompiler.{m})
  (full : FullTarget rows (domains.templates C))
  {Γ : Context.{m}} (reflects : ∀ code : Map Γ russellUniverse.{m}, localCompiler.identity.converts code code)

include reflects in
/-- Read the row output in the same sort, cube and typed arity fixed
    by the original named result type of the selected written branch. -/
theorem written_result_denotes (operation : header.signature.Operation) (row : rows.Row operation)
    (entry : Γ.At (header.signature.head operation).cube)
    (chosen : config.point Γ (header.signature.head operation).sort (header.signature.head operation).cube = some entry)
    (generic : (config.parameters Γ operation).apply entry = genericCube (header.signature.head operation).cube) :
    (∃ (scope : Type m) (names : Names VarLabel scope) (site : Prefix J scope),
      site.arity = (header.signature.head operation).inputs ∧
      (source.constructors.resultAt (header.rawOperation operation)).Reads source.sortDeclarations.names names site
        ((header.signature.head operation).sort, (header.signature.head operation).cube)) ∧
    Denotes header (environment rows config localCompiler full)
      (.core (((environment rows config localCompiler full).result Γ operation).read (rows.output row)))
      (rows.output row) := by
  refine ⟨source.constructors.checked_result header operation, _, rfl, ?_⟩
  exact (((environment rows config localCompiler full).host Γ).read_exact _ _).mp
    (read_row_exact rows config localCompiler full reflects operation entry chosen generic row)

end SourceProfile

end
end NatCubical.Glue.Sections.SignatureConstructorObservation
