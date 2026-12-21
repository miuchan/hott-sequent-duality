import CubicalUnitalWrittenCompiler
import CubicalNativeWrittenHeadReplay

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open FormationCompiler (Derivation)
open ScheduledRussellProducts (Small)
open DependentPaths (Ambient)
open NativeCutProof (CompiledReadingConversion ExactNativeComputations replacePremise symmetricConversion_underPremise)
open CutBoundary (KanOperands)

variable {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {system : ExactNativeComputations}

local notation "Replay" => fun first next => CompiledReadingConversion first next system

abbrev CompiledReadingOptions {c : Presheaf.{0}} {n : Nat} {s : Telescope c n}
    (system : ExactNativeComputations) (before after : Option (SurfaceReading s)) : Prop :=
  Option.Rel (fun first next => CompiledReadingConversion first next system) before after

local notation "Options" => CompiledReadingOptions system

private theorem replacePremise_at {I : Type} [DecidableEq I] {F : I → Type u}
    (before : ∀ i, F i) (index : I) (value : F index) :
    replacePremise before index value index = value := by
  unfold replacePremise
  rw [dite_eq_left (Eq.refl index)]

/-- Both endpoints select the same normalized annotation because an
exact native computation preserves its entire literal observation. -/
theorem NativeCutProof.CompiledReadingConversion.presentUnital {first next : SurfaceReading s}
    (path : Replay first next) : Replay (unitalReading first) (unitalReading next) := by
  have observed := path.preserves_inferred
  cases first with
  | mk leftType leftValue leftTerm =>
    cases next with
    | mk rightType rightValue rightTerm =>
      obtain ⟨typeEq, valueEq, formEq⟩ := InferredMember.mk.inj observed
      change leftType = rightType at typeEq
      subst rightType
      have values : leftValue = rightValue := eq_of_heq valueEq
      subst rightValue
      have forms : leftTerm.read.formation = rightTerm.read.formation := eq_of_heq formEq
      unfold unitalReading
      change Replay
        (.ofDecorated (.convert leftTerm.read.formation.unital (FibrantIso.identity leftType) leftTerm))
        (.ofDecorated (.convert rightTerm.read.formation.unital (FibrantIso.identity leftType) rightTerm))
      rw [← forms]
      exact symmetricConversion_underPremise path
        (NativeJudgement.convert leftTerm.read.formation.unital (FibrantIso.identity leftType))
        (fun move => .convert leftTerm.read.formation.unital (FibrantIso.identity leftType) move)

theorem CompiledReadingOptions.presentUnital {before after : Option (SurfaceReading s)}
    (replay : Options before after) :
    Options (before.map unitalReading) (after.map unitalReading) := by
  cases replay with
  | none => exact .none
  | some same => exact .some same.presentUnital

namespace CompiledBoundaryReplay

variable {host : LexicalHost}

private theorem path_rechecks {ambient : Ambient c} (form : Derivation _ ambient)
    {lower low upper high : SurfaceReading s} {line body : SurfaceReading s.dimension}
    (left : Replay lower low) (right : Replay upper high)
    (inside : Replay line body) {result : SurfaceReading s}
    (checked : CutBoundary.path host form lower upper line = some result) :
    ∃ next, CutBoundary.path host form low high body = some next ∧ Replay result next := by
  obtain ⟨premises, rfl⟩ := (CutBoundary.path_exact host form lower upper line result).mp checked
  obtain ⟨atLower, lowerReplay⟩ := replay_path_lower premises left
  obtain ⟨atUpper, upperReplay⟩ := replay_path_upper atLower right
  obtain ⟨atLine, lineReplay⟩ := replay_path_line atUpper inside
  exact ⟨_, (CutBoundary.path_exact host form low high body _).mpr ⟨atLine, rfl⟩,
    (lowerReplay.trans (upperReplay.trans lineReplay))⟩

/-- The same checked boundary and conversions are used for all
three declared Path premises, including in the enlarged line scope.
The alternate premises also give the same rejection behavior. -/
theorem path_compiled {ambient : Ambient c} (form : Derivation _ ambient)
    {lower low upper high : SurfaceReading s} {line body : SurfaceReading s.dimension}
    (left : Replay lower low) (right : Replay upper high)
    (inside : Replay line body) :
    Options (CutBoundary.path host form lower upper line) (CutBoundary.path host form low high body) :=
  optionRelation_of_rechecks (fun _ => path_rechecks form left right inside)
    (fun _ checked => by
      obtain ⟨result, accepted, replay⟩ := path_rechecks form left.reverse right.reverse inside.reverse checked
      exact ⟨result, accepted, replay.reverse⟩)

private theorem glue_rechecks (formed : DependentGlue.Formation c)
    {base nextBase : SurfaceReading s} {part nextPart : SurfaceReading (.face s formed.input.face)}
    (left : Replay base nextBase) (right : Replay part nextPart)
    {result : SurfaceReading s} (checked : CutBoundary.glue host formed base part = some result) :
    ∃ next, CutBoundary.glue host formed nextBase nextPart = some next ∧ Replay result next := by
  obtain ⟨premises, rfl⟩ := (CutBoundary.glue_exact host formed base part result).mp checked
  obtain ⟨atBase, baseReplay⟩ := replay_glue_base premises left
  obtain ⟨atPart, partReplay⟩ := replay_glue_part atBase right
  exact ⟨_, (CutBoundary.glue_exact host formed nextBase nextPart _).mpr ⟨atPart, rfl⟩,
    (baseReplay.trans partReplay)⟩

theorem glue_compiled (formed : DependentGlue.Formation c)
    {base nextBase : SurfaceReading s} {part nextPart : SurfaceReading (.face s formed.input.face)}
    (left : Replay base nextBase) (right : Replay part nextPart) :
    Options (CutBoundary.glue host formed base part) (CutBoundary.glue host formed nextBase nextPart) :=
  optionRelation_of_rechecks (fun _ => glue_rechecks formed left right)
    (fun _ checked => by
      obtain ⟨result, accepted, replay⟩ := glue_rechecks formed left.reverse right.reverse checked
      exact ⟨result, accepted, replay.reverse⟩)

private theorem compose_cap_rechecks (ambient : Lexical.TypeReading (Russell.UATransport.intervalProduct c))
    (walls : KanOperands s) {cap nextCap : SurfaceReading s} (replay : Replay cap nextCap)
    {result : SurfaceReading s} (checked : CutBoundary.compose host ambient cap walls = some result) :
    ∃ next, CutBoundary.compose host ambient nextCap walls = some next ∧ Replay result next := by
  obtain ⟨premises, rfl⟩ := (CutBoundary.compose_exact host ambient cap walls result).mp checked
  obtain ⟨next, replayed⟩ := replay_kan_cap premises replay
  exact ⟨_, (CutBoundary.compose_exact host ambient nextCap walls _).mpr ⟨next, rfl⟩, replayed⟩

theorem compose_cap_compiled (ambient : Lexical.TypeReading (Russell.UATransport.intervalProduct c))
    (walls : KanOperands s) {cap nextCap : SurfaceReading s} (replay : Replay cap nextCap) :
    Options (CutBoundary.compose host ambient cap walls) (CutBoundary.compose host ambient nextCap walls) :=
  optionRelation_of_rechecks (fun _ => compose_cap_rechecks ambient walls replay)
    (fun _ checked => by
      obtain ⟨result, accepted, backwards⟩ := compose_cap_rechecks ambient walls replay.reverse checked
      exact ⟨result, accepted, backwards.reverse⟩)

private theorem compose_wall_rechecks (ambient : Lexical.TypeReading (Russell.UATransport.intervalProduct c))
    (cap : SurfaceReading s) {arity : Nat} (guards : Fin arity → WrittenFace s)
    {before after : ∀ i, SurfaceReading (.dimension (.face s (guards i).interpret.face))} (index : Fin arity)
    (replay : Replay (before index) (after index)) (others : ∀ i, i ≠ index → before i = after i)
    {result : SurfaceReading s} (checked : CutBoundary.compose host ambient cap ⟨arity, guards, before⟩ = some result) :
    ∃ next, CutBoundary.compose host ambient cap ⟨arity, guards, after⟩ = some next ∧ Replay result next := by
  obtain ⟨premises, rfl⟩ := (CutBoundary.compose_exact host ambient cap ⟨arity, guards, before⟩ result).mp checked
  obtain ⟨next, replayed⟩ := replay_kan_wall premises index replay
  have table : replacePremise before index (after index) = after := by
    funext i
    by_cases selected : i = index
    · subst i
      unfold replacePremise
      rw [dite_eq_left (Eq.refl index)]
    · simp only [replacePremise, dite_eq_right selected, others i selected]
  have accepted := (CutBoundary.compose_exact host ambient cap _ next.result).mpr ⟨next, rfl⟩
  change CutBoundary.compose host ambient cap ⟨arity, guards, replacePremise before index (after index)⟩ = some _ at accepted
  have same := congrArg (fun terms => CutBoundary.compose host ambient cap ⟨arity, guards, terms⟩) table.symm
  exact ⟨_, same.trans accepted, replayed⟩

/-- Actual Kan row replacement keeps all other wall scopes and
selected conversions, and replays through the checked filling. -/
theorem compose_wall_compiled (ambient : Lexical.TypeReading (Russell.UATransport.intervalProduct c))
    (cap : SurfaceReading s) {arity : Nat} (guards : Fin arity → WrittenFace s)
    {before after : ∀ i, SurfaceReading (.dimension (.face s (guards i).interpret.face))} (index : Fin arity)
    (replay : Replay (before index) (after index)) (others : ∀ i, i ≠ index → before i = after i) :
    Options (CutBoundary.compose host ambient cap ⟨arity, guards, before⟩)
      (CutBoundary.compose host ambient cap ⟨arity, guards, after⟩) :=
  optionRelation_of_rechecks (fun _ => compose_wall_rechecks ambient cap guards index replay others)
    (fun _ checked => by
      obtain ⟨result, accepted, backwards⟩ := compose_wall_rechecks ambient cap guards index replay.reverse
        (fun i different => (others i different).symm) checked
      exact ⟨result, accepted, backwards.reverse⟩)

end CompiledBoundaryReplay

private theorem readingOptions_bind {A : Type u} {B : Type v} {C : Type w} {D : Type z}
    {rel : A → B → Prop} {out : C → D → Prop} {first : Option A} {next : Option B}
    {left : A → Option C} {right : B → Option D}
    (inputs : Option.Rel rel first next) (use : ∀ a b, rel a b → Option.Rel out (left a) (right b)) :
    Option.Rel out (first.bind left) (next.bind right) := by
  cases inputs with
  | none => exact .none
  | some same => exact use _ _ same

theorem CompiledReadingOptions.recheck {first next : Option (SurfaceReading s)} {value : SurfaceReading s}
    (replay : Options first next) (seen : first = some value) :
    ∃ after, next = some after ∧ Replay value after := by
  cases replay with
  | none => cases seen
  | some moved =>
    cases Option.some.inj seen
    exact ⟨_, rfl, moved⟩

theorem CompiledReadingOptions.symm {first next : Option (SurfaceReading s)}
    (replay : Options first next) : Options next first := by
  cases replay with
  | none => exact .none
  | some moved => exact .some moved.reverse

variable {host : Host} {decls : VariableDeclarations s}

/-- Replaying any combination of the three declared Path premises
preserves both failure and the actual output of the normalized-premise
compiler, including its native conversion witness. -/
theorem eliminateUnital_pathAt_compiled (family : Expr .formation n (s.dimensionCount + 1))
    {lower low upper high : CutSource s decls} {line body : CutSource s.dimension decls.dimensionExtension}
    (left : Options (eliminateUnital host lower) (eliminateUnital host low))
    (right : Options (eliminateUnital host upper) (eliminateUnital host high))
    (inside : Options (eliminateUnital host line) (eliminateUnital host body)) :
    Options (eliminateUnital host (.pathAt family lower upper line))
      (eliminateUnital host (.pathAt family low high body)) := by
  simp only [eliminateUnital, eliminateWith]
  apply CompiledReadingOptions.presentUnital
  cases infer host s.dimension decls.dimensionExtension family with
  | none => exact .none
  | some formed =>
    simp only [Option.bind_eq_bind, Option.bind_some]
    exact readingOptions_bind left (fun _ _ lowerReplay =>
      readingOptions_bind right (fun _ _ upperReplay =>
        readingOptions_bind inside (fun _ _ lineReplay =>
          CompiledBoundaryReplay.path_compiled formed.expected.form lowerReplay upperReplay lineReplay)))

theorem eliminateUnital_glue_compiled (formed : DependentGlue.Formation c)
    {base nextBase : CutSource s decls}
    {part nextPart : CutSource (.face s formed.input.face) (decls.faceExtension formed.input.face)}
    (left : Options (eliminateUnital host base) (eliminateUnital host nextBase))
    (right : Options (eliminateUnital host part) (eliminateUnital host nextPart)) :
    Options (eliminateUnital host (.glue formed base part))
      (eliminateUnital host (.glue formed nextBase nextPart)) := by
  simp only [eliminateUnital, eliminateWith]
  exact CompiledReadingOptions.presentUnital (readingOptions_bind left (fun _ _ baseReplay =>
    readingOptions_bind right (fun _ _ partReplay => CompiledBoundaryReplay.glue_compiled formed baseReplay partReplay)))

theorem eliminateUnital_composeCap_compiled {arity : Nat} (family : Expr .formation n (s.dimensionCount + 1))
    (guards : Fin arity → WrittenFace s) (walls : ∀ i, CutSource
      (.dimension (.face s (guards i).interpret.face))
      (decls.faceExtension (guards i).interpret.face).dimensionExtension)
    {cap nextCap : CutSource s decls}
    (replay : Options (eliminateUnital host cap) (eliminateUnital host nextCap)) :
    Options (eliminateUnital host (.compose family cap guards walls))
      (eliminateUnital host (.compose family nextCap guards walls)) := by
  simp only [eliminateUnital, eliminateWith]
  apply CompiledReadingOptions.presentUnital
  cases infer host s.dimension decls.dimensionExtension family with
  | none => exact .none
  | some formed =>
    apply readingOptions_bind replay
    intro lower nextLower moved
    cases allTable (fun i => eliminateWith host unitalReading (walls i)) with
    | none => exact .none
    | some table => exact CompiledBoundaryReplay.compose_cap_compiled formed ⟨arity, guards, table⟩ moved

private theorem OptionsTableReplay {arity : Nat} {Site : Fin arity → Presheaf.{0}}
    {K : Fin arity → Nat} {scopes : ∀ i, Telescope (Site i) (K i)}
    {first next : ∀ i, Option (SurfaceReading (scopes i))} (index : Fin arity)
    (checked : Options (first index) (next index))
    (others : ∀ i, i ≠ index → first i = next i) :
    Option.Rel (fun before after => Replay (before index) (after index) ∧
      ∀ i, i ≠ index → before i = after i) (allTable first) (allTable next) := by
  have forward {left right : ∀ i, Option (SurfaceReading (scopes i))}
      (atIndex : Options (left index) (right index))
      (fixed : ∀ i, i ≠ index → left i = right i) (before : ∀ i, SurfaceReading (scopes i))
      (reads : allTable left = some before) :
      ∃ after, allTable right = some after ∧ Replay (before index) (after index) ∧
        ∀ i, i ≠ index → before i = after i := by
    obtain ⟨atRight, found, changed⟩ := atIndex.recheck (allTable_get reads index)
    refine ⟨replacePremise before index atRight, ?_, ?_⟩
    · apply allTable_complete
      intro i
      by_cases selected : i = index
      · subst i
        simpa only [replacePremise_at] using found
      · rw [← fixed i selected, allTable_get reads i, replacePremise, dite_eq_right selected]
    · refine ⟨?_, ?_⟩
      · simpa only [replacePremise_at] using changed
      · intro i different
        simp only [replacePremise, dite_eq_right different]
  apply optionRelation_of_rechecks (forward checked others)
  intro after accepted
  obtain ⟨before, reads, moved, fixed⟩ := forward checked.symm
    (fun i different => (others i different).symm) after accepted
  exact ⟨before, reads, moved.reverse, fun i different => (fixed i different).symm⟩

theorem eliminateUnital_composeWall_compiled {arity : Nat} (family : Expr .formation n (s.dimensionCount + 1))
    (cap : CutSource s decls) (guards : Fin arity → WrittenFace s)
    {before after : ∀ i, WallSource (decls := decls) guards i} (index : Fin arity)
    (replay : Options (eliminateUnital host (before index)) (eliminateUnital host (after index)))
    (others : ∀ i, i ≠ index → before i = after i) :
    Options (eliminateUnital host (.compose family cap guards before))
      (eliminateUnital host (.compose family cap guards after)) := by
  simp only [eliminateUnital, eliminateWith]
  apply CompiledReadingOptions.presentUnital
  cases infer host s.dimension decls.dimensionExtension family with
  | none => exact .none
  | some formed =>
    cases eliminateWith host unitalReading cap with
    | none => exact .none
    | some lower =>
      simp only [Option.bind_eq_bind, Option.bind_some]
      have walls := OptionsTableReplay index replay (fun i different =>
        congrArg (eliminateUnital host) (others i different))
      exact readingOptions_bind walls (fun _ _ ⟨moved, fixed⟩ =>
        CompiledBoundaryReplay.compose_wall_compiled formed lower guards index moved fixed)

private theorem relateOptions_map {A : Type u} {B : Type v} {C : Type w} {D : Type z}
    {r : A → B → Prop} {q : C → D → Prop} {first : Option A} {next : Option B}
    {left : A → C} {right : B → D}
    (inputs : Option.Rel r first next) (map : ∀ a b, r a b → q (left a) (right b)) :
    Option.Rel q (first.map left) (next.map right) := by
  cases inputs with
  | none => exact .none
  | some same => exact .some (map _ _ same)

private theorem readingOptions_refl (input : Option (SurfaceReading s)) : Options input input := by
  cases input with
  | none => exact .none
  | some reading => exact .some (.refl _)

private def SelectedReadingReplay (system : ExactNativeComputations) {A : Small c} {goal : Derivation c A}
    (first next : SurfaceAt s goal) : Prop :=
  first.member = next.member ∧ CompiledReadingConversion (.ofDecorated first.term) (.ofDecorated next.term) system

private theorem selected_rechecks (registry : Conversions) {A : Small c} (goal : Derivation c A)
    {before after : SurfaceReading s} (replay : Replay before after)
    {read : SurfaceAt s goal} (checked : before.coerce registry goal = some read) :
    ∃ next, after.coerce registry goal = some next ∧ SelectedReadingReplay system read next := by
  obtain ⟨term, formed, offered, moved⟩ := replay.coerce registry goal read checked
  exact ⟨⟨read.member, term, formed⟩, offered, rfl, moved⟩

private theorem selected_options (registry : Conversions) {A : Small c} (goal : Derivation c A)
    {before after : SurfaceReading s} (replay : Replay before after) :
    Option.Rel (SelectedReadingReplay system) (before.coerce registry goal) (after.coerce registry goal) :=
  optionRelation_of_rechecks (fun _ => selected_rechecks registry goal replay)
    (fun _ accepted => by
      obtain ⟨read, found, member, moved⟩ := selected_rechecks registry goal replay.reverse accepted
      exact ⟨read, found, member.symm, moved.reverse⟩)

private theorem selected_decode (read : Reading c) {first next : SurfaceAt s read.formed.expected.form}
    (replay : SelectedReadingReplay system first next) :
    Replay (.ofDecorated (read.atDecodedFormation first).term)
      (.ofDecorated (read.atDecodedFormation next).term) := by
  cases next with
  | mk value term exactFormation =>
    obtain ⟨same, moved⟩ := replay
    change first.member = value at same
    subst value
    exact (moved.decode exactFormation)

private theorem pair_options {domain : Small c} {family : Small domain.family.total}
    (registry : Conversions) (head : Derivation c domain) (tail : Derivation _ family)
    {lhs nextLhs rhs nextRhs : Option (SurfaceReading s)}
    (left : Options lhs nextLhs) (right : Options rhs nextRhs) :
    Options
      (do let first ← lhs; let lower ← first.coerce registry head; let second ← rhs
          let upper ← second.coerce registry (.pull tail lower.member.member)
          return .ofDecorated (.pair tail lower.term upper.term))
      (do let first ← nextLhs; let lower ← first.coerce registry head; let second ← nextRhs
          let upper ← second.coerce registry (.pull tail lower.member.member)
          return .ofDecorated (.pair tail lower.term upper.term)) := by
  apply readingOptions_bind left
  intro first moved firstReplay
  apply readingOptions_bind (selected_options registry head firstReplay)
  rintro lower ⟨value, term, formation⟩ ⟨same, lowerReplay⟩
  change lower.member = value at same
  subst value
  apply readingOptions_bind right
  intro second changed replay
  apply readingOptions_bind (selected_options registry (.pull tail lower.member.member) replay)
  rintro upper ⟨value, nextTerm, nextFormation⟩ ⟨same, upperReplay⟩
  change upper.member = value at same
  subst value
  have leftMove := lowerReplay.pairLeft tail upper.term
  have rightMove := upperReplay.pairRight tail term
  exact .some ((leftMove.trans rightMove))

/-- Every named root supplies the two results of the normalized
checker, with the complete literal inference and native conversion.
The option relation also requires matching failures. -/
def CompiledNormalizedRootReplay (system : ExactNativeComputations) (host : Host) (rule : RootRelation) : Prop :=
  ∀ {site : Presheaf.{0}} {k : Nat} {scope : Telescope site k} {variables : VariableDeclarations scope}
    {first next : CutSource scope variables}, rule.moves first next →
      CompiledReadingOptions system (eliminateUnital host first) (eliminateUnital host next)

/-- Exact native replay through every typed written context follows
from exact native replay at the roots. In particular, dependent
application, projections and all boundary contexts keep the actual
selection of heads, fibres and registered conversions. -/
theorem ContextStep.replay_normalized_compiled {rule : RootRelation} {first next : CutSource s decls}
    (move : ContextStep rule first next) (roots : CompiledNormalizedRootReplay system host rule) :
    Options (eliminateUnital host first) (eliminateUnital host next) := by
  induction move with
  | root atRoot => exact roots atRoot
  | ascribeBuilt type _ ih =>
    simp only [eliminateUnital, eliminateWith]
    apply CompiledReadingOptions.presentUnital
    cases infer host _ _ type with
    | none => exact .none
    | some formed =>
      simp only [Option.bind_eq_bind, Option.bind_some]
      exact readingOptions_bind ih (fun _ _ moved =>
        readingOptions_bind (selected_options host.lexical.conversions formed.expected.form moved)
          (fun a b replay => .some replay.2))
  | ascribeBuiltCode code _ ih =>
    simp only [eliminateUnital, eliminateWith]
    apply CompiledReadingOptions.presentUnital
    cases infer host _ _ code with
    | none => exact .none
    | some formed =>
      simp only [Option.bind_eq_bind, Option.bind_some]
      exact readingOptions_bind ih (fun _ _ moved =>
        readingOptions_bind (selected_options host.lexical.conversions formed.formed.expected.form moved)
          (fun _ _ replay => .some (selected_decode formed replay)))
  | cut change _ ih =>
    simp only [eliminateUnital, eliminateWith]
    exact CompiledReadingOptions.presentUnital (relateOptions_map ih (fun _ _ replay =>
      (replay.pull change.target change.geometry.code)))
  | lambda head _ ih =>
    simp only [eliminateUnital, eliminateWith]
    exact CompiledReadingOptions.presentUnital (relateOptions_map ih (fun _ _ replay =>
      (replay.lambda head)))
  | applyFn arg _ ih =>
    simp only [eliminateUnital, eliminateWith]
    exact CompiledReadingOptions.presentUnital (readingOptions_bind ih (fun _ _ moved =>
      readingOptions_bind (readingOptions_refl (eliminateUnital host arg)) (fun _ _ argument =>
        (moved.applyOptions host.lexical.conversions argument))))
  | applyArg fn _ ih =>
    simp only [eliminateUnital, eliminateWith]
    exact CompiledReadingOptions.presentUnital (readingOptions_bind (readingOptions_refl (eliminateUnital host fn))
      (fun _ _ function => readingOptions_bind ih (fun _ _ moved =>
        (function.applyOptions host.lexical.conversions moved))))
  | pairLeft head tail right _ ih =>
    simp only [eliminateUnital, eliminateWith]
    exact CompiledReadingOptions.presentUnital
      (pair_options host.lexical.conversions head tail ih (readingOptions_refl (eliminateUnital host right)))
  | pairRight head tail left _ ih =>
    simp only [eliminateUnital, eliminateWith]
    exact CompiledReadingOptions.presentUnital
      (pair_options host.lexical.conversions head tail (readingOptions_refl (eliminateUnital host left)) ih)
  | first _ ih =>
    simp only [eliminateUnital, eliminateWith]
    exact CompiledReadingOptions.presentUnital (readingOptions_bind ih (fun _ _ moved =>
      moved.firstOptions))
  | second _ ih =>
    simp only [eliminateUnital, eliminateWith]
    exact CompiledReadingOptions.presentUnital (readingOptions_bind ih (fun _ _ moved =>
      moved.secondOptions))
  | pathAbstract _ ih =>
    simp only [eliminateUnital, eliminateWith]
    exact CompiledReadingOptions.presentUnital (relateOptions_map ih (fun _ _ moved =>
      moved.pathAbstract))
  | pathLower family upper body _ ih =>
    exact eliminateUnital_pathAt_compiled family ih (readingOptions_refl (eliminateUnital host upper))
      (readingOptions_refl (eliminateUnital host body))
  | pathUpper family lower body _ ih =>
    exact eliminateUnital_pathAt_compiled family (readingOptions_refl (eliminateUnital host lower)) ih
      (readingOptions_refl (eliminateUnital host body))
  | pathBody family lower upper _ ih =>
    exact eliminateUnital_pathAt_compiled family (readingOptions_refl (eliminateUnital host lower))
      (readingOptions_refl (eliminateUnital host upper)) ih
  | pathApply pos _ ih =>
    simp only [eliminateUnital, eliminateWith]
    exact CompiledReadingOptions.presentUnital (readingOptions_bind ih (fun _ _ moved =>
      (moved.pathApplyOptions pos)))
  | glueBase formed part _ ih =>
    exact eliminateUnital_glue_compiled formed ih (readingOptions_refl (eliminateUnital host part))
  | gluePart formed base _ ih =>
    exact eliminateUnital_glue_compiled formed (readingOptions_refl (eliminateUnital host base)) ih
  | unglue _ ih =>
    simp only [eliminateUnital, eliminateWith]
    exact CompiledReadingOptions.presentUnital (readingOptions_bind ih (fun _ _ moved =>
      moved.unglueOptions))
  | composeCap family guards walls _ ih =>
    exact eliminateUnital_composeCap_compiled family guards walls ih
  | composeWall family cap guards index _ others ih =>
    exact eliminateUnital_composeWall_compiled family cap guards index ih others

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource
