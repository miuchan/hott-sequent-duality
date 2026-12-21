import CubicalLexicalDirectOrientedWrittenEmpty
import CubicalLexicalDirectCheckedAliasReduction

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open SimpleFunctions (ReductionJoin)
open PresheafNat (terminal fibrantNat)

variable {context : Presheaf.{0}} {scope : Telescope context count} {decls : VariableDeclarations scope}
variable {host : Host} {base : RootRelation}

/-- The written seal is independent of the base computation. Old
consumers of the checked calculus retain exactly the previous
specialization. -/
def OrientedWrittenEmptyStepFor (base : RootRelation) (host : Host) (first next : ScriptClass scope decls) : Prop :=
  (QuotientScriptStep base first next ∧
    (WrittenEmptySealed host first → WrittenEmptySealed host next)) ∨
  (¬ WrittenEmptySealed host first ∧ QuotientScriptStep (writtenEmptySealRules host) first next)

theorem orientedWrittenEmpty_original_iff {first next : ScriptClass scope decls} :
    OrientedWrittenEmptyStepFor (checkedScriptWithCutRepair host) host first next ↔
      OrientedWrittenEmptyStep host first next :=
  Iff.rfl

private noncomputable def phase (host : Host) (state : ScriptClass scope decls) : Nat := by
  classical
  exact if WrittenEmptySealed host state then 0 else 1

theorem orientedWrittenEmptyFor_stronglyNormalizing (host : Host)
    (base : RootRelation) (terminates : WellFounded (fun next first : ScriptClass scope decls =>
      QuotientScriptStep base first next)) :
    WellFounded (fun next first : ScriptClass scope decls => OrientedWrittenEmptyStepFor base host first next) := by
  let order : WellFoundedRelation (ScriptClass scope decls) :=
    ⟨fun next first => QuotientScriptStep base first next, terminates⟩
  refine Subrelation.wf ?_ (InvImage.wf (fun q => (phase host q, q)) (Prod.lex Nat.lt_wfRel order).wf)
  intro next first step
  change Prod.Lex Nat.lt order.rel (phase host next, next) (phase host first, first)
  classical
  rcases step with ⟨old, keeps⟩ | ⟨fresh, insert⟩
  · by_cases markedFirst : WrittenEmptySealed host first
    · have markedNext := keeps markedFirst
      simp only [phase, ite_eq_left markedFirst, ite_eq_left markedNext]
      exact .right _ old
    · by_cases markedNext : WrittenEmptySealed host next
      · simp only [phase, ite_eq_left markedNext, ite_eq_right markedFirst]
        exact .left _ _ (Nat.zero_lt_succ 0)
      · simp only [phase, ite_eq_right markedFirst, ite_eq_right markedNext]
        exact .right _ old
  · have markedNext : WrittenEmptySealed host next := ⟨first, insert⟩
    simp only [phase, ite_eq_left markedNext, ite_eq_right fresh]
    exact .left _ _ (Nat.zero_lt_succ 0)

private theorem writtenEmptySeal_sound (host : Host) : RootSound (writtenEmptySealRules host) host := by
  intro _ _ _ _ _ _ edge
  cases (WrittenEmptySealRoot.equation edge) with
  | equation empty left right same => exact ContextualEquality.empty_face empty left right same

theorem OrientedWrittenEmptyStepFor.reading_eq (sound : RootSound base host)
    {first next : ScriptClass scope decls} (step : OrientedWrittenEmptyStepFor base host first next) (receiver : Conversions) :
    (compileScriptClass host first).bind (ParameterSurface.infer receiver) =
      (compileScriptClass host next).bind (ParameterSurface.infer receiver) := by
  rcases step with ⟨old, _⟩ | ⟨_, written⟩
  · exact old.reading_eq sound receiver
  · exact written.reading_eq (writtenEmptySeal_sound host) receiver

theorem orientedWrittenEmptyFor_atRepresentative (replay : RootScriptReplay base)
    (first : CutSource scope decls) (next : ScriptClass scope decls)
    (step : OrientedWrittenEmptyStepFor base host (scriptClass first) next) :
    ∃ written : CutSource scope decls, scriptClass written = next ∧
      ((ContextStep base first written ∧
        (WrittenEmptySealed host (scriptClass first) → WrittenEmptySealed host (scriptClass written))) ∨
      (¬ WrittenEmptySealed host (scriptClass first) ∧ ContextStep (writtenEmptySealRules host) first written)) := by
  rcases step with ⟨old, keeps⟩ | ⟨fresh, inserted⟩
  · obtain ⟨written, moved, classEq⟩ := (QuotientScriptStep.atRepresentative replay first next).mp old
    exact ⟨written, classEq, .inl ⟨moved, fun marked => classEq.symm ▸ keeps marked⟩⟩
  · obtain ⟨written, moved, classEq⟩ :=
      (QuotientScriptStep.atRepresentative (writtenEmptySeal_replay host) first next).mp inserted
    exact ⟨written, classEq, .inr ⟨fresh, moved⟩⟩

abbrev checkedAliasesWithOrientedEmpty (host : Host) : ScriptClass scope decls → ScriptClass scope decls → Prop :=
  OrientedWrittenEmptyStepFor (checkedWithNameAliasRules host) host

theorem checkedAliasesWithOrientedEmpty_stronglyNormalizing (host : Host) :
    WellFounded (fun next first : ScriptClass scope decls => checkedAliasesWithOrientedEmpty host first next) :=
  orientedWrittenEmptyFor_stronglyNormalizing host (checkedWithNameAliasRules host)
    (checkedWithNameAliasRules_stronglyNormalizing host)

theorem OrientedWrittenEmptyStep.into_checkedAliases {first next : ScriptClass scope decls}
    (step : OrientedWrittenEmptyStep host first next) :
    checkedAliasesWithOrientedEmpty host first next := by
  rcases step with ⟨old, keeps⟩ | ⟨fresh, inserted⟩
  · exact .inl ⟨QuotientScriptStep.weakenRoots (fun move => Or.inl move) old, keeps⟩
  · exact .inr ⟨fresh, inserted⟩

/-- All compatible alias steps at unsealed terms are retained.
The sealing guard imposes no new check at an unsealed source. -/
theorem ContextStep.checkedNameAlias_into_orientedEmpty {first next : CutSource scope decls}
    (alias : ContextStep (checkedNameAliasRules host) first next)
    (fresh : ¬ WrittenEmptySealed host (scriptClass first)) :
    checkedAliasesWithOrientedEmpty host (scriptClass first) (scriptClass next) :=
  .inl ⟨⟨first, next, alias.weakenRoots (fun root => Or.inr root), rfl, rfl⟩, fun marked => (fresh marked).elim⟩

theorem ContextStep.checkedNameAlias_cutFree_into_orientedEmpty {first next : CutSource scope decls}
    (alias : ContextStep (checkedNameAliasRules host) first next) (cutFree : first.SourceCutFree) :
    checkedAliasesWithOrientedEmpty host (scriptClass first) (scriptClass next) :=
  alias.checkedNameAlias_into_orientedEmpty (sourceCutFree_unsealed cutFree)

private theorem contextualSeal_passiveSpine_none {first next : CutSource scope decls}
    (entry : ContextStep (writtenEmptySealRules host) first next) : next.passiveSpine = none := by
  induction entry with
  | root ready => cases ready; rfl
  | ascribeBuilt _ _ ih | ascribeBuiltCode _ _ ih | cut _ _ ih => simp only [passiveSpine, ih, Option.map_none]
  | _ => rfl

/-- The passive ascription/cut chain of a named opaque wall cannot
already contain a seal. The canonical quotation ends in a variable. -/
theorem passiveSpine_unsealed {term : CutSource scope decls} {shape : PassiveSpine}
    (observed : term.passiveSpine = some shape) :
    ¬ WrittenEmptySealed host (scriptClass term) := by
  rintro ⟨_, before, after, entered, _, actual⟩
  have scripts := Quotient.exact (s := scriptSetoid scope decls) actual
  have empty := (contextualSeal_passiveSpine_none entered).symm.trans (scripts.passiveSpine_eq.trans observed)
  cases empty

theorem ContextStep.checkedNameAlias_passive_into_orientedEmpty {first next : CutSource scope decls}
    (alias : ContextStep (checkedNameAliasRules host) first next) {shape : PassiveSpine}
    (observed : first.passiveSpine = some shape) :
    checkedAliasesWithOrientedEmpty host (scriptClass first) (scriptClass next) :=
  alias.checkedNameAlias_into_orientedEmpty (passiveSpine_unsealed observed)

theorem ContextStep.checkedNameAlias_passiveSpine_eq {first next : CutSource scope decls}
    (alias : ContextStep (checkedNameAliasRules host) first next) : first.passiveSpine = next.passiveSpine := by
  induction alias with
  | root ready => cases ready; rfl
  | ascribeBuilt _ _ ih | ascribeBuiltCode _ _ ih | cut _ _ ih => simp only [passiveSpine, ih]
  | _ => rfl

/-- Every compatible chain of aliases along a passive opaque wall
spine persists in the combined quotient reduction. -/
theorem ContextSteps.checkedNameAlias_passive_into_orientedEmpty {first next : CutSource scope decls}
    (aliases : ContextSteps (checkedNameAliasRules host) first next) {shape : PassiveSpine}
    (observed : first.passiveSpine = some shape) :
    SimpleFunctions.ReductionPath (checkedAliasesWithOrientedEmpty host) (scriptClass first) (scriptClass next) := by
  induction aliases with
  | refl => exact .refl _
  | more edge _ ih =>
    exact .more (edge.checkedNameAlias_passive_into_orientedEmpty observed)
      (ih (edge.checkedNameAlias_passiveSpine_eq.symm.trans observed))

theorem actual_false_face_oriented_alias_join :
    ∃ (host : Host) (context : Presheaf.{0}) (count : Nat)
      (scope : Telescope context count) (decls : VariableDeclarations scope)
      (source left right : CutSource scope decls),
      PrincipalRoot host source left ∧ PrincipalRoot host source right ∧
      OppositeDeclaredEndpointPair source left right ∧
      ReductionJoin (checkedAliasesWithOrientedEmpty host) (scriptClass left) (scriptClass right) := by
  obtain ⟨host, context, count, scope, decls, source, left, right, leftRoot, rightRoot, opposite, joined⟩ :=
    actual_false_face_oriented_written_join
  exact ⟨host, context, count, scope, decls, source, left, right, leftRoot, rightRoot, opposite,
    joined.map id (fun edge => edge.into_checkedAliases)⟩

/-- Two accepted primitive names with the same exact reading can
use their genuine alias contraction in the combined calculus. -/
theorem checkedAliasesWithOrientedEmpty_names_join {first next : Nat}
    {left right : SurfaceReading scope}
    (leftAt : Derives host (decls := decls) (.name first) left)
    (rightAt : Derives host (decls := decls) (.name next) right)
    (same : left.inferredMember = right.inferredMember) :
    ReductionJoin (checkedAliasesWithOrientedEmpty host)
      (scriptClass (.name first : CutSource scope decls)) (scriptClass (.name next : CutSource scope decls)) := by
  rcases Nat.lt_trichotomy first next with smaller | equal | larger
  · have move : ContextStep (checkedNameAliasRules host) (.name next) (.name first) :=
      .root (.alias smaller rightAt leftAt same.symm)
    exact ⟨_, .refl _, .single (move.checkedNameAlias_cutFree_into_orientedEmpty True.intro)⟩
  · subst next
    exact ⟨_, .refl _, .refl _⟩
  · have move : ContextStep (checkedNameAliasRules host) (.name first) (.name next) :=
      .root (.alias larger leftAt rightAt same)
    exact ⟨_, .single (move.checkedNameAlias_cutFree_into_orientedEmpty True.intro), .refl _⟩

private def numeralAt (scope : Telescope context count) : SurfaceReading scope :=
  let type := fibrantNat.reindex (⟨fun _ => (), fun _ _ => rfl⟩ : Map context terminal)
  let value : Section type := ⟨⟨fun site => ⟨site, (7 : Nat)⟩, fun _ _ => rfl⟩, fun _ => rfl⟩
  .ofDecorated (.given (.given type) value)

private def nameFixture : Host where
  lexical := {
    conversions := ⟨fun _ _ => none⟩
    typeName _ _ := none
    termName scope _ := some (numeralAt scope)
    pathHead _ := none
    pathBoundary _ := none
    glueBoundary _ := none
    kanBoundary _ _ := none }
  name _ _ := none
  meaning _ _ _ := none
  extension {_} {_} _ {_} {_} _ _ := none

theorem actual_checked_alias_in_oriented_empty :
    ∃ host : Host, let scope := Telescope.empty terminal
      let decls := VariableDeclarations.default scope
      checkedAliasesWithOrientedEmpty host (scriptClass (.name 1 : CutSource scope decls))
        (scriptClass (.name 0 : CutSource scope decls)) := by
  let scope := Telescope.empty terminal
  let decls := VariableDeclarations.default scope
  have accepts (label : Nat) : Derives nameFixture (.name (decls := decls) label) (numeralAt scope) := .name rfl
  have actual : ContextStep (checkedNameAliasRules nameFixture) (.name (decls := decls) 1) (.name 0) :=
    .root (.alias (Nat.zero_lt_succ 0) (accepts 1) (accepts 0) rfl)
  exact ⟨nameFixture, actual.checkedNameAlias_cutFree_into_orientedEmpty True.intro⟩

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource
