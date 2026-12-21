import CubicalSignatureInferredResultSorts
import CubicalSignatureInferredComputationSemantics
import CubicalPresheafNatElimination

namespace NatCubical.Glue.Sections.SignatureInferredResultRealization

open BoundSides (CubeSub)
open PrincipalMatching PrincipalMatching.DecodedConstructors
open DeclarativeRaw.Named (Names)
open SignatureIdentityCompiler SignatureSurface
open ConstructorIdentityIntegration
open SignatureInferredResultSorts (Candidate)

universe m

section TerminalDisplay

variable (A : Presheaf.{m})

def terminal : Map A Russell.terminalContext := ⟨fun _ => (), fun _ _ => rfl⟩

/-- The concrete terminal display uses the original carrier cubes as
    its fibres, preserving every signed restriction. -/
def display : Displayed.{0,m} Russell.terminalContext where
  fibre {d} _ := A.At d
  restrict value sub := A.restrict value sub
  identity value := heq_of_eq (A.identity value)
  compose value first next := heq_of_eq (A.compose value first next)
  congruent := by
    intro d e parameter value first next same
    exact heq_of_eq (A.congruent value same)

def unpack : Map (display A).total A := ⟨fun value => value.2, fun _ _ => rfl⟩

def pack : Map A (display A).total := ⟨fun value => ⟨(), value⟩, fun _ _ => rfl⟩

theorem pack_unpack {d : Nat} (point : (display A).total.At d) :
    (pack A).apply ((unpack A).apply point) = point := by
  rcases point with ⟨⟨⟩, _⟩
  rfl

/-- No choice of a replacement carrier or projection is needed.
    The native composing operation is transported through the exact
    terminal display. -/
def ambient (kan : Kan Cofibrations.original (terminal A)) : Fibrant.{0,m} Russell.terminalContext :=
  ⟨display A, kan.transfer (unpack A) (pack A) (fun _ => Unit.ext _ _) (fun _ => rfl) (pack_unpack A)⟩

def terminalProjection : FamilyMap (display A).projection (terminal A) (Map.identityMap Russell.terminalContext) :=
  ⟨unpack A, fun _ => Unit.ext _ _⟩

theorem preserves_comp (kan : Kan Cofibrations.original (terminal A)) :
    (terminalProjection A).Preserves (ambient A kan).kan kan := by
  intro d box allowed
  rfl

end TerminalDisplay

section Names

variable {A : Presheaf.{m}} (kan : Kan Cofibrations.original (terminal A))

def code (Γ : Context.{m}) : Map Γ russellUniverse.{m} :=
  MemberInput.typeCode (ambient A kan) Γ

/-- Read the genuine cube by forgetting its canonical terminal
    coordinate and the index of the decoded family. -/
def projection (Γ : Context.{m}) :
    Map (Russell.decodeFibrant (code kan Γ)).family.total A :=
  (MemberInput.realized (Γ := Γ) (ambient A kan)).value.thenMap (unpack A)

private theorem realized_preserves {Γ : Context.{m}} {fibres : Fibrant.{m+1,m} Γ}
    (same : (ambient A kan).reindex (MemberInput.terminalMap Γ) = fibres) :
    ((ambient A kan).family.realizedMap (MemberInput.terminalMap Γ) (congrArg Fibrant.family same)).Preserves
      fibres.kan (ambient A kan).kan := by
  subst fibres
  exact (ambient A kan).reindex_preserves (MemberInput.terminalMap Γ)

def projectionFamily (Γ : Context.{m}) :
    FamilyMap (Russell.decodeFibrant (code kan Γ)).family.projection (terminal A) (MemberInput.terminalMap Γ) :=
  ⟨projection kan Γ, fun _ => rfl⟩

/-- The derived interpretation preserves the original chosen
    composition, not only the underlying restriction maps. -/
theorem projection_preserves (Γ : Context.{m}) :
    (projectionFamily kan Γ).Preserves (Russell.decodeFibrant (code kan Γ)).kan kan := by
  intro d box allowed
  let first := MemberInput.realized (Γ := Γ) (ambient A kan)
  have preserved : first.Preserves (Russell.decodeFibrant (code kan Γ)).kan (ambient A kan).kan :=
    realized_preserves kan (Russell.decodeFibrant_classify _).symm
  have sameBox : (terminalProjection A).mapBox (first.mapBox box) = (projectionFamily kan Γ).mapBox box := by
    apply Box.ext_components rfl rfl rfl
    intros
    rfl
  exact ((congrArg (unpack A).apply (preserved box allowed)).trans
    (preserves_comp A kan (first.mapBox box) allowed)).trans (kan.compose_equal sameBox _ _)

variable {Γ : Context.{m}}

/-- Name an actual section of the model carrier at its canonical code. -/
def name (value : Map Γ A) : MemberAt (code kan Γ) :=
  ⟨Term.named (MemberInput.memberTerm (ambient A kan) (value.thenMap (pack A))),
    MemberInput.memberTerm_at (ambient A kan) (value.thenMap (pack A))⟩

def forget (value : MemberAt (code kan Γ)) : Map Γ A :=
  value.term.name.thenMap (projection kan Γ)

theorem forget_name (value : Map Γ A) : forget kan (name kan value) = value :=
  Map.equal_of_apply_eq fun point =>
    congrArg (unpack A).apply (MemberInput.memberTerm_reads (ambient A kan) (value.thenMap (pack A)) point)

theorem name_forget (value : MemberAt (code kan Γ)) : (name kan (forget kan value)).term.name = value.term.name := by
  apply Map.equal_of_apply_eq
  intro d point
  apply (MemberInput.lifts (Γ := Γ) (ambient A kan)).ext
  · exact ((name kan (forget kan value)).atParameter point).trans (value.atParameter point).symm
  · exact (MemberInput.memberTerm_reads (ambient A kan) ((forget kan value).thenMap (pack A)) point).trans
      (pack_unpack A ((MemberInput.realized (Γ := Γ) (ambient A kan)).value.apply (value.term.name.apply point)))

/-- The constructor frontend can use its ordinary result-name node with
    the canonical fibre and map determined by the actual carrier. -/
def resultName {d : Nat} (parameter : Map Γ (representable d)) :
    SignatureUnifiedSurface.ResultName Γ A d :=
  .member parameter (ambient A kan) (pack A)

theorem resultName_exact {d : Nat} (parameter : Map Γ (representable d)) (value : A.At d) :
    (resultName kan parameter).read value = .member (code kan Γ) (name kan (parameter.thenMap (nameMap value))) := by
  rfl

theorem named_result_reads {d : Nat} (parameter : Map Γ (representable d)) (value : A.At d) :
    forget kan (name kan (parameter.thenMap (nameMap value))) = parameter.thenMap (nameMap value) :=
  forget_name kan _

/-- Read an actual coordinate of a synthesized member after checking its
    code against the one derived from the native carrier. -/
def readAt (host : Host.{m}) {d : Nat} (point : Γ.At d) : Synthesized Γ → Option (A.At d)
  | .member _ supplied =>
    match host.member (expected := code kan Γ) supplied with
    | none => none
    | some member => some ((forget kan member).apply point)
  | .code _ | .codePath _ _ => none

theorem readAt_name (host : Host.{m}) (reflexive : host.converts (code kan Γ) (code kan Γ))
    {d : Nat} (point : Γ.At d) (value : Map Γ A) :
    readAt kan host point (.member (code kan Γ) (name kan value)) = some (value.apply point) := by
  have recognized : host.member (expected := code kan Γ) (name kan value) = some (name kan value) :=
    (host.member_eq_some (name kan value) (name kan value)).mpr
      ⟨reflexive, rfl⟩
  simp only [readAt, recognized, forget_name]

theorem readAt_resultName (host : Host.{m}) (reflexive : host.converts (code kan Γ) (code kan Γ))
    {d e : Nat} (point : Γ.At d) (parameter : Map Γ (representable e)) (value : A.At e) :
    readAt kan host point ((resultName kan parameter).read value) =
      some ((nameMap value).apply (parameter.apply point)) :=
  (resultName_exact kan parameter value) ▸ readAt_name kan host reflexive point _

/-- The native code is constant in the parameter context.
    The actual classifier commutes with arbitrary substituted names. -/
theorem code_reindex {Δ : Context.{m}} (change : Map Δ Γ) :
    change.thenMap (code kan Γ) = code kan Δ := by
  apply Map.equal_of_apply_eq
  intro degree point
  change ((ambient A kan).reindex (MemberInput.terminalMap Γ)).reindex (nameMap (change.apply point)) =
    ((ambient A kan).reindex (MemberInput.terminalMap Δ)).reindex (nameMap point)
  rw [(ambient A kan).reindex_compose, (ambient A kan).reindex_compose]
  exact congrArg (ambient A kan).reindex (Map.equal_of_apply_eq (fun _ => rfl))

end Names

section PointNames

/-- A point constructor needs no supplied dimension name. -/
def pointParameter (Γ : Context.{m}) : Map Γ (representable 0) :=
  ⟨fun _ => Quot.mk _ Fin.elim0, fun _ _ => Quot.sound fun slot => slot.elim0⟩

theorem pointParameter_unique {Γ : Context.{m}} (parameter : Map Γ (representable 0)) :
    parameter = pointParameter Γ := by
  apply Map.equal_of_apply_eq
  intro d point
  induction parameter.apply point using Quot.ind with
  | mk substitution => exact Quot.sound fun slot => slot.elim0

/-- Inhabited base change also reflects equality for native sort codes.
    This does not require a general reflection rule for varying motives. -/
theorem constant_code_reindex_iff {A B : Presheaf.{m}}
    (first : Kan Cofibrations.original (terminal A)) (next : Kan Cofibrations.original (terminal B))
    {Γ Δ : Context.{m}} (change : Map Δ Γ) (point : Δ.At 0) :
    change.thenMap (code first Γ) = change.thenMap (code next Γ) ↔ code first Γ = code next Γ := by
  constructor
  · intro same
    have equality : code first Δ = code next Δ :=
      (code_reindex first change).symm.trans (same.trans (code_reindex next change))
    let back := (pointParameter Γ).thenMap (nameMap point)
    exact (code_reindex first back).symm.trans
      ((congrArg back.thenMap equality).trans (code_reindex next back))
  · intro same
    exact congrArg change.thenMap same

end PointNames

section Catalog

variable {J : SortCategory.{m,m}} {SortLabel : Type m} {sorts : Names SortLabel J.Obj}
  {model : Diagram.{m,m,m} J}

/-- Existing model carriers supply their chosen composition operations.
    Fibres, codes, projections and result names are derived from them. -/
abbrev Operations (model : Diagram.{m,m,m} J) :=
  ∀ i, Kan Cofibrations.original (terminal (model.carrier i))

variable (operations : Operations model)

def candidate (Γ : Context.{m}) {label : SortLabel} (selected : sorts.Reference label) :
    Candidate sorts model Γ :=
  ⟨label, selected.val, selected.property, code (operations selected.val) Γ,
    projection (operations selected.val) Γ⟩

/-- Enumerate the declared names and derive their candidates from the
    actual carrier diagram. Unresolved labels add no candidate. -/
def catalog (Γ : Context.{m}) (labels : List SortLabel) : List (Candidate sorts model Γ) :=
  labels.filterMap fun label => (sorts.read label).map (candidate operations Γ)

theorem catalog_exact (Γ : Context.{m}) (labels : List SortLabel) (entry : Candidate sorts model Γ) :
    entry ∈ catalog operations Γ labels ↔
      ∃ label ∈ labels, ∃ selected : sorts.Reference label, entry = candidate operations Γ selected := by
  rw [catalog, List.mem_filterMap]
  constructor
  · rintro ⟨label, present, found⟩
    obtain ⟨selected, _, same⟩ := Option.map_eq_some_iff.mp found
    exact ⟨label, present, selected, same.symm⟩
  · rintro ⟨label, present, selected, rfl⟩
    exact ⟨label, present, Option.map_eq_some_iff.mpr ⟨selected, sorts.read_exact selected, rfl⟩⟩

end Catalog

section Rows

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {signature : Signature J} {model : Diagram.{m,m,m} J} {Γ : Context.{m}}
  (operations : Operations model) (rows : DemandInterpretation (signature.profile C) model)
  (operation : signature.Operation)

def nameOutput (parameter : Map Γ (representable (signature.head operation).cube)) (row : rows.Row operation) :
    Synthesized Γ :=
  (resultName (operations (signature.head operation).sort) parameter).read (rows.output row)

/-- Naming a constructor result and reading it on any incoming cube
    returns the signed restriction of its actual row output. -/
theorem nameOutput_reads (host : Host.{m}) (reflects : ∀ code : Map Γ russellUniverse.{m}, host.converts code code)
    {d : Nat} (point : Γ.At d) (parameter : Map Γ (representable (signature.head operation).cube))
    (row : rows.Row operation) :
    readAt (operations (signature.head operation).sort) host point (nameOutput operations rows operation parameter row) =
      some ((nameMap (rows.output row)).apply (parameter.apply point)) :=
  readAt_resultName _ host (reflects _) point parameter (rows.output row)

end Rows

section InferredComputations

open SignatureGeneratedComputations (Occurrence Reading)
open SignatureLexicalTypeClosure (Value)

variable {J : SortCategory.{m,m}} {signature : InterleavedSignature J}
  {registry : HeadResolution.Registry signature}
  {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {domains : Signature.Domains signature.lower} {Y : Diagram.{m,m,m} J}
  {records : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (signature.lower.profile C) Y}
  {environment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,m} domains records}
  {external : SignatureExternalProducts.Host.{m}} {full : LedgerIteration.FullTarget records (domains.templates C)}
  {supplier : SignatureCompleteTerms.Supplier registry environment Value}
  {SortLabel VarLabel : Type m} (sorts : Names SortLabel J.Obj) {X : Diagram.{m,m,m} J}
  (operations : Operations X) (declaredNames : List SortLabel)
  {state : SignatureComputationScopes.State.{m} Value} {source : Occurrence registry}

/-- The result catalog for each checked motive is built from the
    model at the recovered based context. Input profiles still use their
    own lexical classifier. -/
noncomputable def computationRequest (parameter : (d : Nat) × state.context.At d)
    (labels : SignatureInferredParameters.Labels VarLabel)
    (classes : SignatureInferredParameters.Classifies (J := J) (SortLabel := SortLabel)
      (VarLabel := VarLabel) state.context)
    (retain : Nat → Synthesized state.context → Bool) (sortEq : DecidableEq J.Obj) :
    SignatureInferredComputationSemantics.Request (external := external) (full := full)
      supplier sorts X VarLabel state source where
  parameter := parameter
  labels := labels
  classes := classes
  retain := retain
  sortEq := sortEq
  catalog reading := catalog operations reading.binder.scope declaredNames

theorem reading_code_exact
    (reading : Reading environment external full supplier
      (SignatureCompleteSignature.termAdapter environment.localCompiler.identity external) state.locals source)
    (sortEq : DecidableEq J.Obj)
    {result : SignatureInferredResultSorts.Match environment.localCompiler.identity reading.motive.code sorts X}
    (selected : SignatureInferredResultSorts.forReading environment.localCompiler.identity reading sortEq
      (catalog operations reading.binder.scope declaredNames) = some result) :
    ∃ token ∈ declaredNames, ∃ entry : sorts.Reference token,
      result.candidate = candidate operations reading.binder.scope entry ∧
        reading.motive.code = code (operations entry.val) reading.binder.scope := by
  have present := (SignatureInferredResultSorts.output_exact environment.localCompiler.identity reading.motive.code
    sortEq (catalog operations reading.binder.scope declaredNames) selected).1
  obtain ⟨token, listed, entry, same⟩ := (catalog_exact operations _ _ _).mp present
  exact ⟨token, listed, entry, same, (environment.localCompiler.identity.sound result.converts).trans
    (congrArg Candidate.code same)⟩

end InferredComputations

namespace AliasedSorts

open LedgerIteration

private def indices : SortCategory where
  Obj := Bool
  Hom _ _ := Unit
  id _ := ()
  thenDo _ _ := ()
  id_then _ := rfl
  then_id _ := rfl
  assoc _ _ _ := rfl

private def declarations : Names Bool indices.Obj where
  lookup := some
  denotes := Eq
  exact _ _ := ⟨Option.some.inj, congrArg some⟩

private def carriers : Diagram indices where
  carrier _ := PresheafNat.naturals
  arrow _ := Map.identityMap _
  identity _ := rfl
  compose _ _ _ := rfl

private def compositions : Operations carriers := fun _ => PresheafNat.natKan

private def chain : DiagramChain DirectedStages.natural indices where
  stage _ := carriers
  advance _ := ⟨fun _ => Map.identityMap _, fun _ _ => rfl⟩
  identity _ := rfl
  compose _ _ _ := rfl

private def signature : Signature indices where
  Constructor := Bool
  declare label := .decoded ⟨.empty, label, 0⟩

private def operation (label : Bool) : signature.Operation := ⟨label, PUnit.unit⟩

private def records : DemandInterpretation (signature.profile chain) carriers where
  Row _ := PUnit
  input _ slot := slot.elim
  output {op} _ :=
    match (show Bool from op.1) with
    | false => (7 : Nat)
    | true => (8 : Nat)

private def context : Context.{0} where
  At _ := PUnit
  restrict _ _ := PUnit.unit
  identity value := by cases value; rfl
  compose _ _ _ := rfl
  congruent := by intros; rfl

private noncomputable def conversions : Host.{0} where
  lookup _ _ := none
  names _ _ _ := False
  lookup_exact _ _ _ := by simp
  converts := Eq
  decide _ _ := Classical.propDecidable _
  sound := id

/-- The two names share the same chosen carrier. Their actual
    constructor rows still retain their own computed outputs. -/
theorem reads_original_row (label : Bool) :
    readAt (compositions label) conversions (d := 0) (PUnit.unit : context.At 0)
      (nameOutput compositions records (operation label) (pointParameter context) PUnit.unit) =
      some (if label then (8 : Nat) else 7) := by
  cases label <;>
    exact nameOutput_reads compositions records (operation _) conversions (fun _ => rfl) (d := 0)
      (PUnit.unit : context.At 0) (pointParameter context) PUnit.unit

private def named (label : Bool) : Candidate declarations carriers context :=
  candidate compositions context (label := label) ⟨label, rfl⟩

theorem single_name_resolves :
    SignatureInferredResultSorts.resolve conversions (code PresheafNat.natKan context)
      (inferInstanceAs (DecidableEq Bool)) (catalog (sorts := declarations) compositions context [false]) =
      some ⟨named false, rfl⟩ :=
  SignatureInferredResultSorts.resolve_singleton conversions _ _ (named false) rfl

/-- A code alone cannot recover the nominal sort when two declarations
    realize the same chosen type. No supplied candidate maps are involved. -/
theorem aliased_names_are_rejected :
    SignatureInferredResultSorts.resolve conversions (code PresheafNat.natKan context)
      (inferInstanceAs (DecidableEq Bool)) (catalog (sorts := declarations) compositions context [false, true]) = none := by
  apply SignatureInferredResultSorts.rejects_ambiguous (first := named false) (next := named true)
  · exact (catalog_exact compositions context [false, true] (named false)).mpr
      ⟨false, List.mem_cons_self, ⟨false, rfl⟩, rfl⟩
  · exact (catalog_exact compositions context [false, true] (named true)).mpr
      ⟨true, List.mem_cons_of_mem _ List.mem_cons_self, ⟨true, rfl⟩, rfl⟩
  · rfl
  · rfl
  · exact (show false ≠ true by decide)

/-- Even an arbitrary search procedure cannot recover both names from
    the common code. A nominal reading must supply the distinction. -/
theorem no_recovery_from_code :
    ¬ ∃ recover : Map context russellUniverse.{0} → Bool,
      ∀ label, recover (named label).code = label := by
  rintro ⟨recover, exact⟩
  exact (show false ≠ true by decide) ((exact false).symm.trans (exact true))

end AliasedSorts

end NatCubical.Glue.Sections.SignatureInferredResultRealization
