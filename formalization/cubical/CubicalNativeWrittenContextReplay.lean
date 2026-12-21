import CubicalNativeWrittenReflectionBoundary
import CubicalNativeOrdinarySpecializationReplay

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.NativeCutProof

open FormationCompiler (Derivation)
open NativeJudgement (CompatibleStep innermostCutRoots)
open ScheduledRussellProducts (Small)
open SimpleFunctions (ReductionJoin ReductionPath)

variable {c : Presheaf.{0}} {n : Nat} {s : Telescope c n}

private abbrev NativeFibreStep (roots : NativeJudgement.RootRelation) {A : Small c} {value : Section A}
    (first next : NativeJudgement true s value) : Prop :=
  CompatibleStep (innermostCutRoots.union roots) first next ∨
    CompatibleStep (innermostCutRoots.union roots) next first

private theorem symmetric_edge_fibre {roots : NativeJudgement.RootRelation} {first next : NativeCutProof s}
    (edge : ContextualComputation roots first next ∨ ContextualComputation roots next first) :
    ∃ proof : NativeJudgement true s first.member,
      next = ⟨first.type, first.member, proof⟩ ∧ NativeFibreStep roots first.proof proof := by
  rcases edge with forward | backward
  · cases contextualComputation_iff_compatible.mp forward with
    | atProof move => exact ⟨_, rfl, .inl move⟩
  · cases contextualComputation_iff_compatible.mp backward with
    | atProof move => exact ⟨_, rfl, .inr move⟩

private theorem symmetric_path_fibre {roots : NativeJudgement.RootRelation} {first next : NativeCutProof s}
    (path : SymmetricConversion (ContextualComputation roots) first next) :
    ∃ proof : NativeJudgement true s first.member,
      next = ⟨first.type, first.member, proof⟩ ∧ ReductionPath (NativeFibreStep roots) first.proof proof := by
  induction path with
  | refl => exact ⟨_, rfl, .refl _⟩
  | more edge _ tail =>
    obtain ⟨_, rfl, move⟩ := symmetric_edge_fibre edge
    obtain ⟨proof, same, trailing⟩ := tail
    exact ⟨proof, same, .more move trailing⟩

/-- Lift a finite symmetric native path through one actual typed
premise. Structural cuts and computation both keep the proof fibre. -/
theorem symmetricConversion_underPremise {roots : NativeJudgement.RootRelation} {A : Small c} {value : Section A}
    {first next : NativeJudgement true s value}
    (path : SymmetricConversion (ContextualComputation roots) ⟨A, value, first⟩ ⟨A, value, next⟩)
    {out : Presheaf.{0}} {target : Telescope out m} {B : Small out} {member : Section B}
    (plug : NativeJudgement true s value → NativeJudgement true target member)
    (position : ∀ {left right}, CompatibleStep (innermostCutRoots.union roots) left right →
      CompatibleStep (innermostCutRoots.union roots) (plug left) (plug right)) :
    SymmetricConversion (ContextualComputation roots) ⟨B, member, plug first⟩ ⟨B, member, plug next⟩ := by
  obtain ⟨last, exactEnd, indexed⟩ := symmetric_path_fibre path
  have same : next = last := eq_of_heq (NativeCutProof.mk.inj exactEnd).2.2
  subst last
  exact indexed.lift (NativeCutProof.mk B member ∘ plug)
    (fun edge => .single (edge.imp
      (fun forward => contextualComputation_iff_compatible.mpr (.atProof (position forward)))
      (fun backward => contextualComputation_iff_compatible.mpr (.atProof (position backward)))))

abbrev writtenReplayNativeRoots : NativeJudgement.RootRelation :=
  specializedBoundaryRoots.union identityRoots

structure ExactNativeComputations where
  roots : NativeJudgement.RootRelation
  preservesFormation : roots.PreservesFormation

def writtenReplayComputations : ExactNativeComputations :=
  ⟨writtenReplayNativeRoots, NativeJudgement.RootRelation.union_preservesFormation
    specializedBoundaryRoots_preservesFormation identityRoots_preservesFormation⟩

/-- Compare literal compiler outputs in the conservative native
calculus or in an extension with a formation preservation proof. -/
abbrev CompiledReadingConversion (first next : SurfaceReading s)
    (system : ExactNativeComputations := writtenReplayComputations) : Prop :=
  SymmetricConversion (ContextualComputation system.roots) (ofReading first) (ofReading next)

theorem CompiledReadingConversion.completed_join {first next : SurfaceReading s} (path : CompiledReadingConversion first next) :
    ReductionJoin CompletedStep (completed (ofReading first)) (completed (ofReading next)) :=
  completed_join_iff_nativeConversion.mpr (path.lift id (fun edge => .single (edge.imp
    withIdentityErasure_iff_compatible.mpr withIdentityErasure_iff_compatible.mpr)))

theorem CompiledReadingConversion.preserves_inferred {system : ExactNativeComputations} {first next : SurfaceReading s}
    (path : CompiledReadingConversion first next system) : first.inferredMember = next.inferredMember := by
  have along {left right : NativeCutProof s} (path : SymmetricConversion (ContextualComputation system.roots) left right) :
      left.inferredMember = right.inferredMember := by
    induction path with
    | refl => rfl
    | more edge _ next =>
      exact (edge.elim (contextualComputation_preserves_inferredMember system.preservesFormation)
        (fun backwards => (contextualComputation_preserves_inferredMember system.preservesFormation backwards).symm)).trans next
  exact (ofReading_inferred_exact first).symm.trans ((along path).trans (ofReading_inferred_exact next))

section Contexts

variable {system : ExactNativeComputations}

local notation "Replay" => fun first next => CompiledReadingConversion first next system

private theorem aligned_reading {first next : SurfaceReading s} (path : Replay first next) :
    ∃ read : ParameterDecorated s first.member, next = SurfaceReading.ofDecorated read := by
  cases next with
  | mk type value term =>
    obtain ⟨sameType, sameMember, _⟩ := InferredMember.mk.inj path.preserves_inferred
    change first.type = type at sameType
    subst type
    have agrees : first.member = value := eq_of_heq sameMember
    subst value
    exact ⟨term, rfl⟩

theorem CompiledReadingConversion.lambda {domain : Small c} (head : Derivation c domain)
    {first next : SurfaceReading (.term s domain)} (path : Replay first next) :
    Replay (.ofDecorated (.lambda head first.term)) (.ofDecorated (.lambda head next.term)) := by
  obtain ⟨_, rfl⟩ := aligned_reading path
  exact symmetricConversion_underPremise path (NativeJudgement.lambda head) (fun edge => .lambda head edge)

theorem CompiledReadingConversion.pathAbstract {first next : SurfaceReading s.dimension}
    (path : Replay first next) :
    Replay (.ofDecorated (.pathAbstract first.term)) (.ofDecorated (.pathAbstract next.term)) := by
  obtain ⟨_, rfl⟩ := aligned_reading path
  exact symmetricConversion_underPremise path NativeJudgement.path (fun edge => .path edge)

theorem CompiledReadingConversion.pull {first next : SurfaceReading s}
    (path : Replay first next) {out : Presheaf.{0}} (target : Telescope out m)
    {change : Map out c} (code : MixedSubstitution.Code out s change) :
    Replay (first.pull target change) (next.pull target change) := by
  obtain ⟨read, rfl⟩ := aligned_reading path
  have under := symmetricConversion_underPremise path
    (NativeJudgement.substitute (newScope := target) rfl code) (fun edge => .underCut code edge)
  have left := (ofReading first).structuralSpecialization_reaches target code
  have right := (ofReading (SurfaceReading.ofDecorated read)).structuralSpecialization_reaches target code
  rw [structuralSpecialization_ofReading] at left right
  have start := SymmetricConversion.of_path
    (left.lift (next := ContextualComputation system.roots) id (fun move => .single (.inl move)))
  have stop := SymmetricConversion.of_path
    (right.lift (next := ContextualComputation system.roots) id (fun move => .single (.inl move)))
  exact start.reverse.trans (under.trans stop)

theorem CompiledReadingConversion.coerce {first next : SurfaceReading s}
    (path : Replay first next) (registry : Conversions)
    {A : Small c} (form : Derivation c A) (selected : SurfaceAt s form)
    (checked : first.coerce registry form = some selected) :
    ∃ term : ParameterDecorated s selected.member, ∃ exactFormation : term.read.formation = form,
      next.coerce registry form = some ⟨selected.member, term, exactFormation⟩ ∧
      Replay (.ofDecorated selected.term) (.ofDecorated term) := by
  obtain ⟨read, rfl⟩ := aligned_reading path
  have sameFormation : first.formation = read.read.formation :=
    eq_of_heq (InferredMember.mk.inj path.preserves_inferred).2.2
  obtain ⟨iso, offered, rfl⟩ := (first.coerce_exact registry form selected).mp checked
  refine ⟨.convert form iso read, rfl, ?_, ?_⟩
  · exact ((SurfaceReading.ofDecorated read).coerce_exact registry form _).mpr
      ⟨iso, by
        change registry.query read.read.formation form = some iso
        rw [← sameFormation]
        exact offered, rfl⟩
  · exact symmetricConversion_underPremise path (NativeJudgement.convert form iso) (fun edge => .convert form iso edge)

theorem CompiledReadingConversion.decode {read : Reading c} {left : SurfaceAt s read.formed.expected.form}
    {right : ParameterDecorated s left.member} (formed : right.read.formation = read.formed.expected.form)
    (path : Replay (.ofDecorated left.term) (.ofDecorated right)) :
    Replay (.ofDecorated (read.atDecodedFormation left).term)
      (.ofDecorated (read.atDecodedFormation (⟨left.member, right, formed⟩ : SurfaceAt s read.formed.expected.form)).term) := by
  let iso := cast (congrArg (FibrantIso read.formed.expected.type) read.decodes.symm)
    (FibrantIso.identity read.formed.expected.type)
  exact symmetricConversion_underPremise path (NativeJudgement.convert read.asType.form iso)
    (fun edge => .convert read.asType.form iso edge)

theorem CompiledReadingConversion.applyArgument (head : SurfaceReading.ProductHead s) {argument : Section head.domain}
    {first next : ParameterDecorated s argument}
    (path : Replay (.ofDecorated first) (.ofDecorated next)) :
    Replay (head.applyExact first) (head.applyExact next) :=
  symmetricConversion_underPremise path (NativeJudgement.apply head.tail head.term.read.allowCuts)
    (fun edge => .applyArg head.tail head.term.read.allowCuts edge)

theorem CompiledReadingConversion.pairLeft {domain : Small c} {family : Small domain.family.total}
    (tail : Derivation _ family) {left : Section domain} {right : Section (family.reindex left.member)}
    (fixed : ParameterDecorated s right) {first next : ParameterDecorated s left}
    (path : Replay (.ofDecorated first) (.ofDecorated next)) :
    Replay (.ofDecorated (.pair tail first fixed)) (.ofDecorated (.pair tail next fixed)) :=
  symmetricConversion_underPremise path (fun proof => NativeJudgement.pair tail proof fixed.read.allowCuts)
    (fun edge => .pairLeft tail fixed.read.allowCuts edge)

theorem CompiledReadingConversion.pairRight {domain : Small c} {family : Small domain.family.total}
    (tail : Derivation _ family) {left : Section domain} {right : Section (family.reindex left.member)}
    (fixed : ParameterDecorated s left) {first next : ParameterDecorated s right}
    (path : Replay (.ofDecorated first) (.ofDecorated next)) :
    Replay (.ofDecorated (.pair tail fixed first)) (.ofDecorated (.pair tail fixed next)) :=
  symmetricConversion_underPremise path (NativeJudgement.pair tail fixed.read.allowCuts)
    (fun edge => .pairRight tail fixed.read.allowCuts edge)

end Contexts

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.NativeCutProof

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open FormationCompiler (Derivation)
open ScheduledRussellProducts (Small)
open SimpleFunctions (ReductionJoin ReductionPath)
open NativeCutProof (CompiledReadingConversion ContextualComputation SymmetricConversion writtenReplayNativeRoots)

variable {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {decls : VariableDeclarations s} {host : Host}

private theorem principal_compiles_to_conversion {first next : CutSource s decls} (root : PrincipalRoot host first next) :
    ∃ before after, Derives host first before ∧ Derives host next after ∧ CompiledReadingConversion before after := by
  obtain ⟨before, after, firstAt, nextAt, replay⟩ := principalRoot_replays_repaired root
  obtain ⟨trace⟩ := firstAt.exactNativeTrace
  have prepare := SymmetricConversion.of_path (trace.reaches_compiled.lift
    (next := ContextualComputation writtenReplayNativeRoots) id (fun move => .single (.inl move)))
  have reduce := SymmetricConversion.of_path ((replay trace).lift
    (next := ContextualComputation writtenReplayNativeRoots) id (fun move =>
      .single ((NativeCutProof.repairedBoundary_in_specialized move).imp id
        (fun compute => compute.weakenRoots (larger := writtenReplayNativeRoots) Or.inl))))
  exact ⟨before, after, firstAt, nextAt, prepare.reverse.trans reduce⟩

private theorem identity_compiles_to_conversion {first next : CutSource s decls}
    (root : IdentityAscriptionRoot host first next) :
    ∃ before after, Derives host first before ∧ Derives host next after ∧ CompiledReadingConversion before after := by
  cases root with
  | erase formed checked offered =>
    rename_i goal written metadata selected
    let wrapped : SurfaceAt s goal.form :=
      ⟨_, .convert goal.form (FibrantIso.identity goal.type) selected.term, rfl⟩
    have chosen : (SurfaceReading.ofDecorated selected.term).coerce host.lexical.conversions goal.form = some wrapped :=
      ((SurfaceReading.ofDecorated selected.term).coerce_exact _ _ wrapped).mpr ⟨_, offered, rfl⟩
    have read : selected.term.read.allowCuts.formation = goal.form := by
      rw [← selected.term.read.allowCuts.eliminate_formation, NativeJudgement.allowCuts_eliminate, selected.formation]
    have erase : NativeCutProof.IdentityErasure (NativeCutProof.ofReading (.ofDecorated wrapped.term))
        (NativeCutProof.ofReading (.ofDecorated selected.term)) := by
      have source : NativeCutProof.ofReading (.ofDecorated wrapped.term) =
          ⟨_, _, .convert selected.term.read.allowCuts.formation (FibrantIso.identity goal.type) selected.term.read.allowCuts⟩ :=
        congrArg (fun form => (⟨_, _, NativeJudgement.convert form (FibrantIso.identity goal.type)
          selected.term.read.allowCuts⟩ : NativeCutProof s)) read.symm
      rw [source]
      exact .erase selected.term.read.allowCuts
    exact ⟨_, _, .ascribeBuilt formed checked chosen, checked, .single (.inl
      (NativeCutProof.withIdentityErasure_iff_compatible.mp (.inr erase.contextual)))⟩

private theorem alias_compiles_to_conversion {first next : CutSource s decls}
    (root : AscriptionAliasRoot host writtenFormationRank first next) :
    ∃ before after, Derives host first before ∧ Derives host next after ∧ CompiledReadingConversion before after := by
  cases root with
  | changeType before after accepted chosen smaller =>
    exact ⟨_, _, .ascribeBuilt before accepted chosen, .ascribeBuilt after accepted chosen, .refl _⟩

/-- Actual checked written steps in the covered frames. The frames
allow arbitrary nesting and reuse the original selected host data. -/
inductive ReplayedWrittenStep (host : Host) : {c : Presheaf.{0}} → {n : Nat} → {s : Telescope c n} →
    {decls : VariableDeclarations s} → CutSource s decls → CutSource s decls → Prop where
  | principal {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {decls : VariableDeclarations s}
      {first next : CutSource s decls} : PrincipalRoot host first next → ReplayedWrittenStep host first next
  | identity {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {decls : VariableDeclarations s}
      {first next : CutSource s decls} : IdentityAscriptionRoot host first next → ReplayedWrittenStep host first next
  | alias {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {decls : VariableDeclarations s}
      {first next : CutSource s decls} : AscriptionAliasRoot host writtenFormationRank first next → ReplayedWrittenStep host first next
  | ascribe {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {decls : VariableDeclarations s}
      {first next : CutSource s decls} (type : Expr .formation n s.dimensionCount) :
      ReplayedWrittenStep host first next → ReplayedWrittenStep host (.ascribeBuilt type first) (.ascribeBuilt type next)
  | ascribeCode {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {decls : VariableDeclarations s}
      {first next : CutSource s decls} (code : Expr .code n s.dimensionCount) :
      ReplayedWrittenStep host first next → ReplayedWrittenStep host (.ascribeBuiltCode code first) (.ascribeBuiltCode code next)
  | cut (ctx : Lexical.SubstitutionContext) {first next : CutSource ctx.source ctx.sourceDecls} :
      ReplayedWrittenStep host first next → ReplayedWrittenStep host (.cut ctx first) (.cut ctx next)
  | lambda {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {decls : VariableDeclarations s}
      {domain : Small c} (head : Derivation c domain)
      {first next : CutSource (.term s domain) (decls.termExtension head)} :
      ReplayedWrittenStep host first next → ReplayedWrittenStep host (.lambda head first) (.lambda head next)
  | pathAbstract {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {decls : VariableDeclarations s}
      {first next : CutSource s.dimension decls.dimensionExtension} :
      ReplayedWrittenStep host first next → ReplayedWrittenStep host (.pathAbstract first) (.pathAbstract next)
  | applyArg {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {decls : VariableDeclarations s}
      (fn : CutSource s decls) {first next : CutSource s decls} :
      ReplayedWrittenStep host first next → ReplayedWrittenStep host (.apply fn first) (.apply fn next)
  | pairLeft {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {decls : VariableDeclarations s}
      {domain : Small c} {family : Small domain.family.total} (head : Derivation c domain)
      (tail : Derivation _ family) (right : CutSource s decls) {first next : CutSource s decls} :
      ReplayedWrittenStep host first next → ReplayedWrittenStep host (.pair head tail first right) (.pair head tail next right)
  | pairRight {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {decls : VariableDeclarations s}
      {domain : Small c} {family : Small domain.family.total} (head : Derivation c domain)
      (tail : Derivation _ family) (left : CutSource s decls) {first next : CutSource s decls} :
      ReplayedWrittenStep host first next → ReplayedWrittenStep host (.pair head tail left first) (.pair head tail left next)

theorem ReplayedWrittenStep.admitted {first next : CutSource s decls} (move : ReplayedWrittenStep host first next) :
    ContextStep (checkedScriptComputations host) first next := by
  induction move with
  | principal step => exact .root (.inl (.inl (.inl (.inl (.inl (.inl (.inl step)))))))
  | identity step => exact .root (.inl (.inl (.inl (.inr step))))
  | alias step => exact .root (.inl (.inr step))
  | ascribe type _ ih => exact .ascribeBuilt type ih
  | ascribeCode code _ ih => exact .ascribeBuiltCode code ih
  | cut ctx _ ih => exact .cut ctx ih
  | lambda head _ ih => exact .lambda head ih
  | pathAbstract _ ih => exact .pathAbstract ih
  | applyArg fn _ ih => exact .applyArg fn ih
  | pairLeft head tail right _ ih => exact .pairLeft head tail right ih
  | pairRight head tail left _ ih => exact .pairRight head tail left ih

/-- Recheck the actual target in the original host. Its literal
compiled output is connected to the original compiled output by
old native steps in either direction. -/
theorem ReplayedWrittenStep.recheck_native {first next : CutSource s decls}
    (move : ReplayedWrittenStep host first next) {read : SurfaceReading s} (accepted : Derives host first read) :
    ∃ result, Derives host next result ∧ CompiledReadingConversion read result := by
  induction move with
  | principal step =>
    obtain ⟨_, _, before, after, convert⟩ := principal_compiles_to_conversion step
    exact ⟨_, after, (sameReading before accepted) ▸ convert⟩
  | identity step =>
    obtain ⟨_, _, before, after, convert⟩ := identity_compiles_to_conversion step
    exact ⟨_, after, (sameReading before accepted) ▸ convert⟩
  | alias step =>
    obtain ⟨_, _, before, after, convert⟩ := alias_compiles_to_conversion step
    exact ⟨_, after, (sameReading before accepted) ▸ convert⟩
  | @cut ctx first next step ih =>
    have literal := accepted.accepts
    change (eliminate host first).map (fun body => body.pull ctx.target ctx.geometry.map) = some read at literal
    obtain ⟨before, body, rfl⟩ := Option.map_eq_some_iff.mp literal
    obtain ⟨_, checked, moves⟩ := ih (eliminate_reflects host first before body)
    exact ⟨_, .cut checked, moves.pull ctx.target ctx.geometry.code⟩
  | lambda head _ ih =>
    cases accepted with
    | lambda body =>
      obtain ⟨_, checked, moves⟩ := ih body
      exact ⟨_, .lambda checked, moves.lambda head⟩
  | pathAbstract _ ih =>
    cases accepted with
    | pathAbstract body =>
      obtain ⟨_, checked, moves⟩ := ih body
      exact ⟨_, .pathAbstract checked, moves.pathAbstract⟩
  | ascribe type _ ih =>
    cases accepted with
    | ascribeBuilt formed body selected =>
      obtain ⟨_, checked, moves⟩ := ih body
      obtain ⟨_, _, offered, convert⟩ := moves.coerce _ _ _ selected
      exact ⟨_, .ascribeBuilt formed checked offered, convert⟩
  | ascribeCode code _ ih =>
    cases accepted with
    | ascribeBuiltCode formed body selected =>
      obtain ⟨_, checked, moves⟩ := ih body
      obtain ⟨_, exact, offered, convert⟩ := moves.coerce _ _ _ selected
      exact ⟨_, .ascribeBuiltCode formed checked offered, convert.decode exact⟩
  | applyArg fn _ ih =>
    cases accepted with
    | apply fnAt seen argAt selected =>
      obtain ⟨_, checked, moves⟩ := ih argAt
      obtain ⟨_, _, offered, convert⟩ := moves.coerce _ _ _ selected
      exact ⟨_, .apply fnAt seen checked offered, convert.applyArgument _⟩
  | pairLeft head tail right _ ih =>
    cases accepted with
    | pair leftAt chosen rightAt selected =>
      obtain ⟨_, checked, moves⟩ := ih leftAt
      obtain ⟨_, _, offered, convert⟩ := moves.coerce _ _ _ chosen
      exact ⟨_, .pair checked offered rightAt selected, convert.pairLeft tail _⟩
  | pairRight head tail left _ ih =>
    cases accepted with
    | pair leftAt chosen rightAt selected =>
      obtain ⟨_, checked, moves⟩ := ih rightAt
      obtain ⟨_, _, offered, convert⟩ := moves.coerce _ _ _ selected
      exact ⟨_, .pair leftAt chosen checked offered, convert.pairRight tail _⟩

/-- The finite written zigzag includes script recoding as well as
both directions of the supported actual checked steps. -/
abbrev ReplayedWrittenConversion (host : Host) (first next : CutSource s decls) : Prop :=
  ReductionPath (fun left right => (ReplayedWrittenStep host left right ∨ ReplayedWrittenStep host right left) ∨
    ScriptEquivalent left right) first next

theorem ReplayedWrittenConversion.admitted {first next : CutSource s decls}
    (path : ReplayedWrittenConversion host first next) :
    ScriptClassConversion (checkedScriptComputations host) (scriptClass first) (scriptClass next) := by
  apply path.lift scriptClass
  intro before after step
  rcases step with (forward | backward) | recoding
  · exact .single (.inl ⟨before, after, forward.admitted, rfl, rfl⟩)
  · exact .single (.inr ⟨after, before, backward.admitted, rfl, rfl⟩)
  · have same : scriptClass before = scriptClass after := Quotient.sound recoding
    rw [same]
    exact .refl _

theorem ReplayedWrittenConversion.recheck_native {first next : CutSource s decls}
    (path : ReplayedWrittenConversion host first next) {read : SurfaceReading s} (accepted : Derives host first read) :
    ∃ result, Derives host next result ∧ CompiledReadingConversion read result := by
  induction path generalizing read with
  | refl => exact ⟨_, accepted, .refl _⟩
  | @more first middle last step _ ih =>
    have rechecked : ∃ middleRead, Derives host middle middleRead ∧ CompiledReadingConversion read middleRead := by
      rcases step with (forward | backward) | recoding
      · exact forward.recheck_native accepted
      · obtain ⟨original, originalAt, _⟩ :=
          (backward.admitted.toEquality (checkedScriptComputations_sound host)).symm.transport accepted
        obtain ⟨final, finalAt, native⟩ := backward.recheck_native originalAt
        have literal := sameReading finalAt accepted
        exact ⟨original, originalAt, literal ▸ native.reverse⟩
      · exact ⟨_, recoding.recheck accepted, .refl _⟩
    obtain ⟨_, middleAt, converted⟩ := rechecked
    obtain ⟨_, done, tail⟩ := ih middleAt
    exact ⟨_, done, converted.trans tail⟩

/-- Conversion of literal compiler outputs also gives the same
completed join for every choice of exact initial native traces. -/
theorem NativeCutProof.CompiledReadingConversion.completed_join_on_exactTraces
    {first next : SurfaceReading s} (path : CompiledReadingConversion first next) {beforeCuts afterCuts : Nat}
    (left : ExactNativeTrace first beforeCuts) (right : ExactNativeTrace next afterCuts) :
    ReductionJoin NativeCutProof.CompletedStep (NativeCutProof.completed left.atProof) (NativeCutProof.completed right.atProof) := by
  obtain ⟨joined, leftDone, rightDone⟩ := path.completed_join
  have leftReady := NativeCutProof.completedPath_of_native
    (left.reaches_compiled.lift (next := NativeCutProof.WithRankedKanWalls) id (fun step => .single (.inl (.inl (.inl (.inl step))))))
  have rightReady := NativeCutProof.completedPath_of_native
    (right.reaches_compiled.lift (next := NativeCutProof.WithRankedKanWalls) id (fun step => .single (.inl (.inl (.inl (.inl step))))))
  exact ⟨joined, leftReady.trans leftDone, rightReady.trans rightDone⟩

theorem ReplayedWrittenConversion.recheck_completed {first next : CutSource s decls}
    (path : ReplayedWrittenConversion host first next) {read : SurfaceReading s} (accepted : Derives host first read) :
    ∃ result, Derives host next result ∧
      ReductionJoin NativeCutProof.CompletedStep
        (NativeCutProof.completed (NativeCutProof.ofReading read)) (NativeCutProof.completed (NativeCutProof.ofReading result)) ∧
      ∀ (left : ExactNativeTrace read first.explicitCuts) (right : ExactNativeTrace result next.explicitCuts),
        ReductionJoin NativeCutProof.CompletedStep (NativeCutProof.completed left.atProof) (NativeCutProof.completed right.atProof) := by
  obtain ⟨result, rechecked, native⟩ := path.recheck_native accepted
  exact ⟨result, rechecked, native.completed_join, native.completed_join_on_exactTraces⟩

namespace CheckedNestedPath

open NamedReflection (identityPayloadHost identityPayload_computedPath)

/-- A genuine written computed Path contraction under a further Path
binder and any checked outer mixed substitution. Both completions
join the exact checked representatives in this instance. -/
theorem path_inside_binder_and_cut (ctx : Lexical.SubstitutionContext)
    (position : BoundSides.Dimension ctx.source.dimension.dimensionCount) :
    let body : CutSource ctx.source.dimension.dimension ctx.sourceDecls.dimensionExtension.dimensionExtension := .name 0
    let first := .cut ctx (.pathAbstract (.pathApply (.pathAbstract body) position))
    let next := .cut ctx (.pathAbstract (.cut (Lexical.SubstitutionContext.singleDimension
      ctx.sourceDecls.dimensionExtension position) body))
    ∃ (before after : SurfaceReading ctx.target),
      Derives identityPayloadHost first before ∧ Derives identityPayloadHost next after ∧
      ReductionJoin (WrittenCompletedStep identityPayloadHost)
        (completeWritten identityPayloadHost (scriptClass first)) (completeWritten identityPayloadHost (scriptClass next)) ∧
      ReductionJoin NativeCutProof.CompletedStep
        (NativeCutProof.completed (NativeCutProof.ofReading before)) (NativeCutProof.completed (NativeCutProof.ofReading after)) := by
  intro body first next
  have inner := identityPayload_computedPath (decls := ctx.sourceDecls.dimensionExtension) position
  have actual : ReplayedWrittenStep identityPayloadHost first next := .cut ctx (.pathAbstract (.principal inner))
  have path : ReplayedWrittenConversion identityPayloadHost first next := .single (.inl (.inl actual))
  obtain ⟨redex⟩ := inner.exact
  have checked := Derives.cut (ctx := ctx) (Derives.pathAbstract redex.sourceAt)
  obtain ⟨after, rechecked, native, _⟩ := path.recheck_completed checked
  exact ⟨_, after, checked, rechecked, writtenCompleted_join_iff_writtenConversion.mpr path.admitted, native⟩

end CheckedNestedPath

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource
