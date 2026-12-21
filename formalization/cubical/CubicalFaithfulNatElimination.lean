import CubicalFaithfulSourceQuotient
import CubicalOpenDependentResult
import CubicalPresheafNatElimination

namespace NatCubical.Glue.Sections.ComposedKanInference.NestedSystems.OpenPrograms

open BoundSides (CubeSub)

theorem OpenExpr.inferAt_unary (rule : Unary source target) (input : OpenExpr Γ source d)
    (env : Environment Γ d) (probe : CubeSub d e) :
    (OpenExpr.unary rule input).inferAt env probe = (input.inferAt env probe).map rule.code := by
  unfold OpenExpr.inferAt Expr.inferAt
  simp only [OpenExpr.instantiate, Expr.elaborate]
  cases read : (input.instantiate env).elaborate probe with
  | none => rfl
  | some checked =>
    have ready : (Term.unary rule checked.program).inferCode = some (rule.code checked.code) := by
      change checked.program.inferCode.map rule.code = _
      rw [checked.accepted, Option.map_some]
    change (certify (.unary rule checked.program)).map CheckedTerm.code = some (rule.code checked.code)
    rw [certify_code ready, Option.map_some]

theorem OpenExpr.closedRead_unary (rule : Unary source target) (input : OpenExpr Γ source d) :
    (OpenExpr.unary rule input).closedRead = input.closedRead.map rule.code := by
  unfold OpenExpr.closedRead OpenExpr.readUnder
  change ((input.selectClosed PartialEnvironment.empty).map (Expr.unary rule)).bind
      (fun term => term.inferAt CubeSub.identity) =
    ((input.selectClosed PartialEnvironment.empty).bind (fun term => term.inferAt CubeSub.identity)).map rule.code
  cases read : input.selectClosed PartialEnvironment.empty with
  | none => rfl
  | some checked =>
    exact inferAt_unary rule (.closed checked) emptyEnvironment CubeSub.identity

end NatCubical.Glue.Sections.ComposedKanInference.NestedSystems.OpenPrograms

namespace NatCubical.Glue.Sections.ComposedKanInference.NativeNat

open AnnotatedJudgementCheck (Language)
open RecursiveKanJudgements (Codes Kernel)
open ScheduledRussellProducts (Small)
open BoundSides (CubeSub Dimension)
open NestedSystems (Expr)
open NestedSystems.OpenPrograms (OpenExpr Environment SourceReadStep)
open OpenDependentResult (Motive)
open FaithfulCodeQuotient (SourceQuotient quote)

variable {context : Language}

/-- The Nat type over an arbitrary ambient presheaf. Cube restriction
moves the ambient parameter and leaves the numeral unchanged. -/
abbrev displayed (context : Presheaf.{0}) : Displayed.{0,0} context where
  fibre _ := Nat
  restrict n _ := n
  identity _ := HEq.rfl
  compose _ _ _ := HEq.rfl
  congruent := by intros; exact HEq.rfl

abbrev type (context : Presheaf.{0}) : Small.{0} context where
  family := displayed context
  kan :=
    { compose box _ := ⟨box.upper, box.cap.2⟩
      atUpper _ _ := rfl
      natural box _ sub := Sigma.ext (Box.end_restrict box.parameter sub true) HEq.rfl
      full box _ active := by
        have onLine := box.sideAt CubeSub.identity active
        change (box.side.value CubeSub.identity active).1 =
          context.restrict box.parameter (CubeSub.identity.lift) at onLine
        rw [cube_lift_identity, context.identity] at onLine
        exact Sigma.ext
          (congrArg (fun value => context.restrict value (CubeSub.close true)) onLine).symm
          (heq_of_eq (congrArg Sigma.snd (box.lower CubeSub.identity active)).symm) }

abbrev natCodes (context : Language) : Codes context (type context.family) where
  Code d := context.Code d × Nat
  denote x := ⟨context.denote x.1, x.2⟩
  rename x sub := (context.rename x.1 sub, x.2)
  rename_denote x sub := Sigma.ext (context.rename_denote x.1 sub) HEq.rfl
  equal x y := context.equal x.1 y.1 && x.2 == y.2
  equal_iff x y := by
    rw [Bool.and_eq_true, context.equal_iff, beq_iff_eq]
    constructor
    · exact fun equality => Sigma.ext equality.1 (heq_of_eq equality.2)
    · exact fun equality => ⟨congrArg Sigma.fst equality, congrArg Sigma.snd equality⟩
  encode := Prod.fst
  sound _ := rfl

def natKernel (context : Language) : Kernel (natCodes context) where
  result raw _ := (context.rename raw.parameter (CubeSub.close true), raw.cap.2)
  result_exact raw valid := by
    apply Sigma.ext
    · exact (context.rename_denote _ _).trans
        (congrArg (fun value => context.family.restrict value (CubeSub.close true))
          (raw.certify (natCodes context).projection ((raw.check_iff (natCodes context).projection).mpr valid)).parameter_exact.symm)
    · change HEq raw.cap.2
        ((raw.certify (natCodes context).projection ((raw.check_iff (natCodes context).projection).mpr valid)).box.cap).2
      exact heq_of_eq (congrArg Sigma.snd
        (raw.certify (natCodes context).projection ((raw.check_iff (natCodes context).projection).mpr valid)).cap_exact).symm

abbrev family (context : Language) : Family :=
  ⟨context, type context.family, .given _, natCodes context, natKernel context⟩

def zero (site : context.Code d) : (family context).Code d := (site, 0)

def nextValue (context : Language) : Map (family context).type.family.total (family context).type.family.total :=
  ⟨fun n => ⟨n.1, n.2 + 1⟩, fun _ _ => rfl⟩

def successor (context : Language) : Unary (family context) (family context) :=
  ⟨nextValue context, fun n => (n.1, n.2+1), fun _ => rfl⟩

/-- Code-reified methods for a dependent Nat elimination. Only the
branches are registered. The eliminator and its reifier are synthesized
by primitive recursion over the actually evaluated numeral. -/
structure Methods (motive : Motive (family context)) where
  zeroValue : Map context.family motive.type.family.total
  zeroIndex : ∀ {d} (site : context.family.At d),
    motive.type.family.projection.apply (zeroValue.apply site) = ⟨site, Nat.zero⟩
  zeroCode : {d : Nat} → context.Code d → motive.family.Code d
  zero_sound : ∀ {d} (site : context.Code d),
    motive.codes.denote (zeroCode site) = zeroValue.apply (context.denote site)
  step : Unary motive.family motive.family
  stepIndex : ∀ {d} (previous : motive.family.At d),
    motive.type.family.projection.apply (step.value.apply previous) =
      (nextValue context).apply (motive.type.family.projection.apply previous)

namespace Methods

variable {motive : Motive (family context)} (methods : Methods motive)

def evaluate (site : context.family.At d) : Nat → motive.family.At d
  | 0 => methods.zeroValue.apply site
  | n+1 => methods.step.value.apply (evaluate site n)

theorem evaluate_index (site : context.family.At d) (n : Nat) :
    motive.type.family.projection.apply (methods.evaluate site n) = ⟨site, n⟩ := by
  induction n with
  | zero => exact methods.zeroIndex site
  | succ n ih =>
    change motive.type.family.projection.apply (methods.step.value.apply (methods.evaluate site n)) = _
    rw [methods.stepIndex, ih]
    rfl

theorem evaluate_natural (site : context.family.At d) (n : Nat) (sub : CubeSub d e) :
    motive.family.restrict (methods.evaluate site n) sub =
      methods.evaluate (context.family.restrict site sub) n := by
  induction n with
  | zero => exact methods.zeroValue.natural site sub
  | succ n ih =>
    change motive.type.family.total.restrict (methods.step.value.apply (methods.evaluate site n)) sub =
      methods.step.value.apply (methods.evaluate (context.family.restrict site sub) n)
    exact (methods.step.value.natural _ sub).trans (congrArg methods.step.value.apply ih)

def encode (site : context.Code d) : Nat → motive.family.Code d
  | 0 => methods.zeroCode site
  | n+1 => methods.step.code (encode site n)

theorem encode_sound (site : context.Code d) (n : Nat) :
    motive.codes.denote (methods.encode site n) = methods.evaluate (context.denote site) n := by
  induction n with
  | zero => exact methods.zero_sound site
  | succ n ih =>
    rw [encode, methods.step.sound, ih]; rfl

def rule : Unary (family context) motive.family where
  value := ⟨fun n => methods.evaluate n.1 n.2, fun n sub => methods.evaluate_natural n.1 n.2 sub⟩
  code n := methods.encode n.1 n.2
  sound n := methods.encode_sound n.1 n.2

theorem code_at (input : (family context).Code d) :
    motive.type.family.projection.apply (motive.codes.denote (methods.rule.code input)) =
      (family context).codes.denote input :=
  (congrArg motive.type.family.projection.apply (methods.rule.sound input)).trans
    (methods.evaluate_index _ _)

def eliminate (input : OpenExpr Γ (family context) d) : OpenExpr Γ motive.family d :=
  .unary methods.rule input

theorem beta_zero (site : context.Code d) : methods.rule.code (zero site) = methods.zeroCode site := rfl

theorem beta_successor (input : (family context).Code d) :
    methods.rule.code ((successor context).code input) = methods.step.code (methods.rule.code input) := rfl

theorem inferAt (input : OpenExpr Γ (family context) d) (env : Environment Γ d) (probe : CubeSub d e) :
    (methods.eliminate input).inferAt env probe = (input.inferAt env probe).map methods.rule.code :=
  OpenExpr.inferAt_unary methods.rule input env probe

theorem beta_open_successor (input : OpenExpr Γ (family context) d) (env : Environment Γ d)
    (probe : CubeSub d e) :
    (methods.eliminate (.unary (successor context) input)).inferAt env probe =
      (OpenExpr.unary methods.step (methods.eliminate input)).inferAt env probe := by
  simp only [methods.inferAt, OpenExpr.inferAt_unary, Option.map_map]
  exact rfl

def literalZero (site : context.Code d) : OpenExpr Γ (family context) d :=
  .closed (.ordinary (.given (zero site)))

theorem beta_open_zero (site : context.Code d) (env : Environment Γ d) (probe : CubeSub d e) :
    (methods.eliminate (literalZero site)).inferAt env probe =
      some (methods.zeroCode (context.rename site probe)) := rfl

/-- If an open argument can select a closed computation, the native
recursor and its successor unfolding actually reduce to one code atom. -/
theorem successor_read_joins (input : OpenExpr Γ (family context) d)
    {code : (family context).Code d} (read : input.closedRead = some code) :
    let result : OpenExpr Γ motive.family d :=
      .closed (.ordinary (.given (methods.step.code (methods.rule.code code))))
    SourceReadStep (methods.eliminate (.unary (successor context) input)) result ∧
      SourceReadStep (.unary methods.step (methods.eliminate input)) result := by
  constructor
  · refine .principal (methods.eliminate (.unary (successor context) input))
      (Nat.zero_lt_succ _) ?_
    simp only [eliminate, OpenExpr.closedRead_unary, read, Option.map_some, methods.beta_successor]
  · refine .principal (.unary methods.step (methods.eliminate input)) (Nat.zero_lt_succ _) ?_
    simp only [eliminate, OpenExpr.closedRead_unary, read, Option.map_some]

def dependentCut (input : OpenExpr Γ (family context) d) : OpenDependentResult.Source motive Γ d where
  argument := input
  body := methods.eliminate (.var .here)

/-- The scheduled eliminator succeeds on exactly the successful
scrutinees and computes the dependent value of the inferred numeral. -/
theorem execute_exact (input : OpenExpr Γ (family context) d) (env : Environment Γ d)
    (probe : CubeSub d e) :
    (OpenDependentResult.execute motive (methods.dependentCut input) env probe).run.map
      (OpenDependentResult.Result.read motive) =
      (input.inferAt env probe).map
        (fun code => ((family context).codes.denote code, methods.evaluate (context.denote code.1) code.2)) := by
  rw [OpenDependentResult.beta]
  cases accepted : input.inferAt env probe with
  | none =>
    change ((input.inferAt env probe).bind _) = none
    rw [accepted]
    rfl
  | some code =>
    apply (OpenDependentResult.principal_some _ _ env probe _).mpr
    refine ⟨code, methods.rule.code code, accepted, ?_, methods.code_at code, ?_⟩
    · change (methods.eliminate (.var .here)).inferAt
        (Environment.extend env (input.instantiate env)) probe = _
      rw [methods.inferAt]
      change (input.inferAt env probe).map methods.rule.code = _
      rw [accepted]
      rfl
    · exact Prod.ext rfl (methods.rule.sound code).symm

/-- Read the stored numeral, then run the native branch recurrence
and land in the actual Russell fibre named by that stored input. -/
theorem execute_accepted (input : OpenExpr Γ (family context) d) (env : Environment Γ d)
    (probe : CubeSub d e) {code : (family context).Code e}
    (accepted : input.inferAt env probe = some code) :
    ∃ result : OpenDependentResult.Result motive e,
      (OpenDependentResult.execute motive (methods.dependentCut input) env probe).run = some result ∧
      result.argument.val = (family context).codes.denote code ∧
      result.project = methods.evaluate (context.denote code.1) code.2 := by
  have checked := methods.execute_exact input env probe
  rw [accepted, Option.map_some] at checked
  obtain ⟨output, ran, same⟩ := Option.map_eq_some_iff.mp checked
  exact ⟨output, ran, congrArg Prod.fst same, congrArg Prod.snd same⟩

theorem quotient_inferAt (input : OpenExpr Γ (family context) d) (env : Environment Γ d) (probe : CubeSub d e) :
    (SourceQuotient.present (methods.eliminate input)).inferAt env probe =
      (input.inferAt env probe).map (fun n => quote motive.codes.language (methods.rule.code n)) := by
  rw [SourceQuotient.inferAt_present, methods.inferAt, Option.map_map]
  rfl

theorem quotient_normal_inferAt (input : OpenExpr Γ (family context) d) (env : Environment Γ d)
    (probe : CubeSub d e) :
    (SourceQuotient.present (methods.eliminate input)).normalize.inferAt env probe =
      (input.inferAt env probe).map (fun n => quote motive.codes.language (methods.rule.code n)) := by
  rw [SourceQuotient.normalize_inferAt, methods.quotient_inferAt]

theorem quotient_beta_successor (input : OpenExpr Γ (family context) d)
    (env : Environment Γ d) (probe : CubeSub d e) :
    (SourceQuotient.present (methods.eliminate (.unary (successor context) input))).inferAt env probe =
      (SourceQuotient.present (.unary methods.step (methods.eliminate input))).inferAt env probe := by
  rw [SourceQuotient.inferAt_present, SourceQuotient.inferAt_present, methods.beta_open_successor]

theorem quotient_code_restrict
    (input : (FaithfulCodeQuotient.family (family context)).Code d) (probe : CubeSub d e) :
    let source := FaithfulCodeQuotient.family (family context)
    let target := FaithfulCodeQuotient.family motive.family
    let rule := FaithfulCodeQuotient.unary methods.rule
    target.codes.rename (rule.code input) probe = rule.code (source.codes.rename input probe) := by
  dsimp only
  apply FaithfulCodeQuotient.denote_injective motive.codes.language
  change (FaithfulCodeQuotient.family motive.family).codes.denote
      ((FaithfulCodeQuotient.family motive.family).codes.rename
        ((FaithfulCodeQuotient.unary methods.rule).code input) probe) =
    (FaithfulCodeQuotient.family motive.family).codes.denote
      ((FaithfulCodeQuotient.unary methods.rule).code
        ((FaithfulCodeQuotient.family (family context)).codes.rename input probe))
  rw [(FaithfulCodeQuotient.family motive.family).codes.rename_denote,
    (FaithfulCodeQuotient.unary methods.rule).sound, (FaithfulCodeQuotient.unary methods.rule).sound,
    (FaithfulCodeQuotient.family (family context)).codes.rename_denote]
  exact methods.rule.value.natural _ probe

theorem execute_recheck (input : OpenExpr Γ (family context) d) (env : Environment Γ d)
    (probe : CubeSub d e) (next : CubeSub e f) {result : OpenDependentResult.Result motive e}
    (accepted : (OpenDependentResult.execute motive (methods.dependentCut input) env probe).run = some result) :
    ∃ pulled : OpenDependentResult.Result motive f,
      (OpenDependentResult.execute motive (methods.dependentCut input) env (probe.thenDo next)).run = some pulled ∧
      pulled.argument.val = (family context).restrict result.argument.val next ∧
      pulled.project = motive.family.restrict result.project next ∧
      (motive.selected result.argument).type.reindex (cubeMap next) = (motive.selected pulled.argument).type :=
  OpenDependentResult.recheck motive (methods.dependentCut input) env probe next accepted

end Methods

namespace MovingNat

open AnnotatedJudgementCheck (intervalLanguage RawBox)

private abbrev base := intervalLanguage
private abbrev numbers := family base

private def number : Map numbers.type.family.total PresheafNat.naturals :=
  ⟨Sigma.snd, fun _ _ => rfl⟩

private abbrev markType : Small numbers.type.family.total :=
  (PresheafNat.discreteMotive (fun n => Fin (n+1))).reindex number

private abbrev MarkCode (d : Nat) := (input : numbers.Code d) × Fin (input.2+1)

private theorem mark_eq {first next : Nat} (same : first = next)
    {a : Fin (first+1)} {b : Fin (next+1)} (value : a.val = b.val) : HEq a b := by
  subst next
  exact heq_of_eq (Fin.ext value)

private def markCodes : Codes numbers.codes.language markType where
  Code := MarkCode
  denote x := ⟨numbers.codes.denote x.1, x.2⟩
  rename x sub := ⟨numbers.codes.rename x.1 sub, x.2⟩
  rename_denote x sub := by
    apply Sigma.ext (numbers.codes.rename_denote x.1 sub)
    rfl
  equal x y := numbers.codes.equal x.1 y.1 && x.2.val == y.2.val
  equal_iff x y := by
    rw [Bool.and_eq_true, numbers.codes.equal_iff, beq_iff_eq]
    constructor
    · intro same
      apply Sigma.ext same.1
      have index : x.1.2 = y.1.2 := congrArg Sigma.snd same.1
      exact mark_eq index same.2
    · intro same
      exact ⟨congrArg Sigma.fst same, congrArg (fun t => t.2.val) same⟩
  encode := Sigma.fst
  sound _ := rfl

private theorem markCapIndex {raw : RawBox markCodes.language numbers.codes.language d}
    (valid : RawBox.Valid markCodes.projection raw) : raw.cap.1.2 = raw.parameter.2 :=
  congrArg Sigma.snd valid.capAt

private def markKernel : Kernel markCodes where
  result raw valid :=
    ⟨numbers.codes.rename raw.parameter (CubeSub.close true),
      cast (congrArg (fun n => Fin (n+1)) (markCapIndex valid)) raw.cap.2⟩
  result_exact raw valid := by
    let checked := raw.certify markCodes.projection ((raw.check_iff markCodes.projection).mpr valid)
    have chosen := markType.kan.atUpper checked.box checked.allowed
    apply Sigma.ext
    · exact (numbers.codes.rename_denote _ _).trans
        ((congrArg (fun value => numbers.restrict value (CubeSub.close true))
          checked.parameter_exact.symm).trans chosen.symm)
    · have comparison := (PresheafNat.discreteMotive (fun n => Fin (n+1))).reindex_preserves
        number checked.box checked.allowed
      have payload : HEq (markType.kan.compose checked.box checked.allowed).2 checked.box.cap.2 :=
        (Sigma.ext_iff.mp comparison).2
      have cap : HEq checked.box.cap.2 raw.cap.2 := (Sigma.ext_iff.mp checked.cap_exact).2
      exact (cast_heq (congrArg (fun n => Fin (n+1)) (markCapIndex valid)) raw.cap.2).trans
        (payload.trans cap).symm

private abbrev marks : Motive numbers :=
  ⟨markType, .given _, markCodes, markKernel⟩

private def methods : Methods marks where
  zeroValue := ⟨fun site => ⟨⟨site, Nat.zero⟩, (0 : Fin 1)⟩, fun _ _ => rfl⟩
  zeroIndex _ := rfl
  zeroCode site := ⟨(site, 0), 0⟩
  zero_sound _ := rfl
  step := ⟨⟨fun mark => ⟨⟨mark.1.1, mark.1.2+1⟩, mark.2.succ⟩, fun _ _ => rfl⟩,
    fun mark => ⟨(mark.1.1, mark.1.2+1), mark.2.succ⟩, fun _ => rfl⟩
  stepIndex _ := rfl

private abbrev ordinary := [numbers]

private def input : OpenExpr ordinary numbers 1 :=
  .compose (.literal 1 true) (.var .here)
    (.cons (.literal 0 true) (.var .here) .nil)

private def environment : Environment ordinary 1 := fun name => by
  cases name with
  | here => exact .ordinary (.given (.literal 0 true, 3))
  | there old => cases old

private def reverse : CubeSub 1 1 := fun name => .literal name false
private def upper : CubeSub 1 0 := fun _ => .top

/-- The actual open scrutinee is a checked guarded composition over
the ambient interval. Its stored member has numeral three. -/
theorem native_accepted :
    input.inferAt environment CubeSub.identity =
      some (.literal 0 true, 3) := by decide

theorem native_named_result :
    ∃ output,
      (OpenDependentResult.execute marks (methods.dependentCut input) environment CubeSub.identity).run =
        some output ∧ output.argument.val.2 = 3 ∧ output.project.2.val = 3 := by
  obtain ⟨output, ran, actual, mark⟩ := methods.execute_accepted input environment CubeSub.identity native_accepted
  exact ⟨output, ran, congrArg Sigma.snd actual, congrArg (fun t => t.2.val) mark⟩

private def label (d : Nat) (out : MarkCode d) : Nat × Nat :=
  (out.1.2+1, out.2.val)

#guard ((methods.eliminate input).inferAt environment (reverse.thenDo upper)).map (label 0) == some (4, 3)
#guard (((methods.eliminate input).inferAt environment upper).map
  (fun x => intervalLanguage.equal x.1.1 .top)) == some true
#guard (((methods.eliminate input).inferAt environment (reverse.thenDo upper)).map
  (fun x => intervalLanguage.equal x.1.1 .bottom)) == some true

end MovingNat
end NatCubical.Glue.Sections.ComposedKanInference.NativeNat
