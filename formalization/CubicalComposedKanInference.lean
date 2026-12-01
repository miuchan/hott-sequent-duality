import CubicalRecursiveKanJudgements

namespace NatCubical.Glue.Sections.ComposedKanInference

open BoundSides (CubeSub Dimension)
open AnnotatedJudgementCheck (Language RawBox Row)
open ScheduledRussellProducts (Small)
open JudgementCompiler (Value)
open RecursiveKanJudgements (Codes Kernel rowObservations)

structure Family where
  context : Language
  type : Small context.family
  formation : FormationCompiler.Derivation context.family type
  codes : Codes context type
  kernel : Kernel codes

abbrev Family.At (family : Family) (d : Nat) := family.type.family.total.At d
abbrev Family.Code (family : Family) (d : Nat) := family.codes.Code d
abbrev Family.Field (family : Family) (d : Nat) := family.codes.Field d
abbrev Family.restrict (family : Family) {d e} (value : family.At d) (sub : CubeSub d e) :=
  family.type.family.total.restrict value sub

/-- A rule that transports one actually computed value to a potentially
different displayed family. Reification is checked against the map. -/
structure Unary (source target : Family) where
  value : Map source.type.family.total target.type.family.total
  code : {d : Nat} → source.Code d → target.Code d
  sound : ∀ {d : Nat} (input : source.Code d),
    target.codes.denote (code input) = value.apply (source.codes.denote input)

/-- A rule requiring a checked relation on two actual operands. The
relation can express a dependent type premise, such as the base of a
product agreeing with the projection of a supplied argument. -/
structure Binary (left right target : Family) where
  valid : {d : Nat} → left.At d → right.At d → Prop
  check : {d : Nat} → left.Code d → right.Code d → Bool
  check_iff : ∀ {d : Nat} (first : left.Code d) (second : right.Code d),
    check first second = true ↔ valid (left.codes.denote first) (right.codes.denote second)
  evaluate : ∀ {d : Nat} (first : left.At d) (second : right.At d), valid first second → target.At d
  code : ∀ {d : Nat} (first : left.Code d) (second : right.Code d),
    valid (left.codes.denote first) (right.codes.denote second) → target.Code d
  sound : ∀ {d : Nat} (first : left.Code d) (second : right.Code d)
    (passed : valid (left.codes.denote first) (right.codes.denote second)),
    target.codes.denote (code first second passed) =
      evaluate (left.codes.denote first) (right.codes.denote second) passed
  valid_restrict : ∀ {d e : Nat} {first : left.At d} {second : right.At d}, valid first second →
    (sub : CubeSub d e) → valid (left.restrict first sub) (right.restrict second sub)
  natural : ∀ {d e : Nat} {first : left.At d} {second : right.At d}
    (passed : valid first second) (sub : CubeSub d e),
    target.restrict (evaluate first second passed) sub =
      evaluate (left.restrict first sub) (right.restrict second sub) (valid_restrict passed sub)

variable {left right target : Family}

def Unary.finish (rule : Unary left target) (input : left.Field d) : target.Field d :=
  ⟨rule.code input.code, (rule.sound input.code).symm ▸ input.derive.mapped rule.value⟩

private def Binary.read (rule : Binary left right target) (first : left.Code d) (second : right.Code d)
    (passed : rule.valid (left.codes.denote first) (right.codes.denote second))
    (actualFirst : JudgementCompiler.ValueAt (left.codes.denote first))
    (actualSecond : JudgementCompiler.ValueAt (right.codes.denote second)) :
    JudgementCompiler.ValueAt (target.codes.denote (rule.code first second passed)) :=
  let ready : rule.valid actualFirst.val actualSecond.val := by
    rw [actualFirst.property, actualSecond.property]
    exact passed
  ⟨rule.evaluate actualFirst.val actualSecond.val ready, by
    obtain ⟨_, rfl⟩ := actualFirst
    obtain ⟨_, rfl⟩ := actualSecond
    exact (rule.sound first second passed).symm⟩

def Binary.finish (rule : Binary left right target) (first : left.Field d) (second : right.Field d)
    (passed : rule.valid (left.codes.denote first.code) (right.codes.denote second.code)) : target.Field d :=
  ⟨rule.code first.code second.code passed,
    .ready (first.derive.compile.map₂ second.derive.compile (rule.read first.code second.code passed))⟩

mutual

/-- Compiled terms may change actual family at a registered rule.
Heterogeneous composition combines premises at the current family. -/
inductive Term : Family → Nat → Type 1
  | known : Family.Field family d → Term family d
  | given : Family.Code family d → Term family d
  | unary : Unary source family → Term source d → Term family d
  | binary : Binary first second family → Term first d → Term second d → Term family d
  | compose : family.context.Code (d+1) → Term family d → Rows family d → Term family d

inductive Rows : Family → Nat → Type 1
  | nil : Rows family d
  | cons : Dimension d → Term family (d+1) → Rows family d → Rows family d

end

mutual

def Term.infer : Term family d → Option (family.Field d)
  | .known field => some field
  | .given code => some ⟨code, .given (family.codes.denote code)⟩
  | .unary rule term => term.infer.map rule.finish
  | .binary rule first second => do
    let f ← first.infer
    let s ← second.infer
    if checked : rule.check f.code s.code = true then
      some (rule.finish f s ((rule.check_iff f.code s.code).mp checked))
    else none
  | .compose base cap sides => do
    let cap ← cap.infer
    let rows ← sides.infer
    let raw : RawBox family.codes.language family.context _ := ⟨base, cap.code, rows.rows⟩
    if checked : raw.check family.codes.projection = true then
      some (family.kernel.finish base cap rows ((raw.check_iff family.codes.projection).mp checked))
    else none

def Rows.infer : Rows family d → Option (family.codes.RowFields d)
  | .nil => some (Codes.RowFields.nil family.codes)
  | .cons face line rest => do
    let line ← line.infer
    let rest ← rest.infer
    return rest.cons face line

end

mutual

/-- This executable projection allocates no proof-relevant graph and is
usable even for an interpreted family with a noncomputable chosen Kan. -/
def Term.inferCode : Term family d → Option (family.Code d)
  | .known field => some field.code
  | .given code => some code
  | .unary rule term => term.inferCode.map rule.code
  | .binary rule first second => do
    let f ← first.inferCode
    let s ← second.inferCode
    if checked : rule.check f s = true then
      some (rule.code f s ((rule.check_iff f s).mp checked))
    else none
  | .compose base cap sides => do
    let cap ← cap.inferCode
    let rows ← sides.inferCode
    let raw : RawBox family.codes.language family.context _ := ⟨base, cap, rows⟩
    if checked : raw.check family.codes.projection = true then
      some (family.kernel.result raw ((raw.check_iff family.codes.projection).mp checked))
    else none

def Rows.inferCode : Rows family d → Option (List (Row family.codes.language d))
  | .nil => some []
  | .cons face line rest => do
    let line ← line.inferCode
    let rest ← rest.inferCode
    return ⟨face, line⟩ :: rest

end

mutual

theorem Term.inferCode_exact : (term : Term family d) → term.inferCode = term.infer.map Codes.Field.code
  | .known _ | .given _ => rfl
  | .unary rule body => by
    simp only [Term.inferCode, Term.infer, Term.inferCode_exact body, Option.map_map]
    rfl
  | .binary rule first second => by
    simp only [Term.inferCode, Term.infer, Term.inferCode_exact first, Term.inferCode_exact second]
    cases first.infer <;> cases second.infer <;> simp [Binary.finish]
  | .compose base cap sides => by
    simp only [Term.infer, Term.inferCode, Term.inferCode_exact cap, Rows.inferCode_exact sides]
    cases cap.infer <;> cases sides.infer <;> simp [Kernel.finish_code]

theorem Rows.inferCode_exact : (rows : Rows family d) → rows.inferCode = rows.infer.map Codes.RowFields.rows
  | .nil => rfl
  | .cons face line tail => by
    simp only [Rows.infer, Rows.inferCode, Term.inferCode_exact line, Rows.inferCode_exact tail]
    cases line.infer <;> cases tail.infer <;> simp [Codes.RowFields.cons]

end

private def pullField {family : Family} (field : family.Field d) (sub : CubeSub d e) :
    family.Field e :=
  ⟨family.codes.rename field.code sub,
    (family.codes.rename_denote field.code sub).symm ▸ field.derive.restricted sub⟩

mutual

def Term.reindex (sub : CubeSub d e) : Term family d → Term family e
  | .known field => .known (pullField field sub)
  | .given code => .given (family.codes.rename code sub)
  | .unary rule term => .unary rule (term.reindex sub)
  | .binary rule first second => .binary rule (first.reindex sub) (second.reindex sub)
  | .compose base cap sides =>
    .compose (family.context.rename base sub.lift) (cap.reindex sub) (sides.reindex sub)

def Rows.reindex (sub : CubeSub d e) : Rows family d → Rows family e
  | .nil => .nil
  | .cons face line rest => .cons (face.subst sub) (line.reindex sub.lift) (rest.reindex sub)

end

private theorem Binary.evaluate_congr (rule : Binary left right target)
    {a c : left.At d} {b f : right.At d}
    (first : a = c) (second : b = f) (ready : rule.valid a b) (later : rule.valid c f) :
      rule.evaluate a b ready = rule.evaluate c f later := by
  subst c
  subst f
  rfl

mutual

theorem Term.infer_reindex : (term : Term family d) → (sub : CubeSub d e) →
    {field : family.Field d} → term.infer = some field →
    ∃ pulled, (term.reindex sub).infer = some pulled ∧
      family.codes.denote pulled.code = family.restrict (family.codes.denote field.code) sub
  | .known field, sub, _, found => by
    cases Option.some.inj found
    exact ⟨_, rfl, family.codes.rename_denote field.code sub⟩
  | .given code, sub, _, found => by
    cases Option.some.inj found
    exact ⟨_, rfl, family.codes.rename_denote code sub⟩
  | @Term.unary origin _ _ rule term, sub, field, found => by
    cases old : term.infer with
    | none => simp [Term.infer, old] at found
    | some input =>
      have selected : some (rule.finish input) = some field := by simpa [Term.infer, old] using found
      cases Option.some.inj selected
      obtain ⟨pulled, read, same⟩ := Term.infer_reindex term sub old
      refine ⟨rule.finish pulled, by simp [Term.reindex, Term.infer, read], ?_⟩
      change family.codes.denote (rule.code pulled.code) =
        family.restrict (family.codes.denote (rule.code input.code)) sub
      rw [rule.sound, rule.sound, same]
      exact (rule.value.natural (origin.codes.denote input.code) sub).symm
  | @Term.binary firstFamily secondFamily _ _ rule first second, sub, field, found => by
    cases f : first.infer with
    | none => simp [Term.infer, f] at found
    | some a =>
      cases s : second.infer with
      | none => simp [Term.infer, f, s] at found
      | some b =>
        by_cases passed : rule.check a.code b.code = true
        · let oldValid := (rule.check_iff a.code b.code).mp passed
          have selected : some (rule.finish a b oldValid) = some field := by
            simpa [Term.infer, f, s, passed] using found
          cases Option.some.inj selected
          obtain ⟨newA, aFound, sameA⟩ := Term.infer_reindex first sub f
          obtain ⟨newB, bFound, sameB⟩ := Term.infer_reindex second sub s
          have valid : rule.valid (firstFamily.codes.denote newA.code) (secondFamily.codes.denote newB.code) := by
            rw [sameA, sameB]
            exact rule.valid_restrict oldValid sub
          have accepted := (rule.check_iff newA.code newB.code).mpr valid
          refine ⟨rule.finish newA newB valid, by simp [Term.reindex, Term.infer, aFound, bFound, accepted], ?_⟩
          change family.codes.denote (rule.code newA.code newB.code valid) =
            family.restrict (family.codes.denote (rule.code a.code b.code oldValid)) sub
          rw [rule.sound, rule.sound, rule.natural]
          exact rule.evaluate_congr sameA sameB _ _
        · simp [Term.infer, f, s, passed] at found
  | .compose base cap sides, sub, field, found => by
    cases c : cap.infer with
    | none => simp [Term.infer, c] at found
    | some oldCap =>
      cases s : sides.infer with
      | none => simp [Term.infer, c, s] at found
      | some oldRows =>
        let raw : RawBox family.codes.language family.context _ := ⟨base, oldCap.code, oldRows.rows⟩
        by_cases accepted : raw.check family.codes.projection = true
        · have valid := (raw.check_iff family.codes.projection).mp accepted
          have chosen : some (family.kernel.finish base oldCap oldRows valid) = some field := by
            simpa [Term.infer, c, s, raw, accepted] using found
          cases Option.some.inj chosen
          obtain ⟨newCap, capFound, capSame⟩ := Term.infer_reindex cap sub c
          obtain ⟨newRows, sidesFound, sidesSame⟩ := Rows.infer_reindex sides sub s
          obtain ⟨newValid, member⟩ :=
            family.kernel.finish_reindex base oldCap oldRows valid sub newCap newRows capSame sidesSame
          have checked := (RawBox.check_iff family.codes.projection _).mpr newValid
          exact ⟨_, by simp [Term.reindex, Term.infer, capFound, sidesFound, checked], member⟩
        · simp [Term.infer, c, s, raw, accepted] at found

theorem Rows.infer_reindex : (rows : Rows family d) → (sub : CubeSub d e) →
    {fields : family.codes.RowFields d} → rows.infer = some fields →
    ∃ pulled, (rows.reindex sub).infer = some pulled ∧
      rowObservations family.codes (fields.rows.map (fun row => row.reindex sub)) =
        rowObservations family.codes pulled.rows
  | .nil, _, _, found => by
    cases Option.some.inj found
    exact ⟨_, rfl, rfl⟩
  | .cons face line tail, sub, fields, found => by
    cases l : line.infer with
    | none => simp [Rows.infer, l] at found
    | some lineValue =>
      cases t : tail.infer with
      | none => simp [Rows.infer, l, t] at found
      | some tailValue =>
        have selected : some (tailValue.cons face lineValue) = some fields := by
          simpa [Rows.infer, l, t] using found
        cases Option.some.inj selected
        obtain ⟨nextLine, code, sameLine⟩ := Term.infer_reindex line sub.lift l
        obtain ⟨nextTail, rows, sameRows⟩ := Rows.infer_reindex tail sub t
        refine ⟨nextTail.cons (face.subst sub) nextLine, by simp [Rows.reindex, Rows.infer, code, rows], ?_⟩
        change (face.subst sub, family.codes.denote (family.codes.rename lineValue.code sub.lift)) ::
            rowObservations family.codes (tailValue.rows.map (fun row => row.reindex sub)) =
            (face.subst sub, family.codes.denote nextLine.code) :: rowObservations family.codes nextTail.rows
        rw [sameRows, family.codes.rename_denote, sameLine]

end

theorem Term.inferCode_reindex (term : Term family d) (sub : CubeSub d e)
    {code : family.Code d} (accepted : term.inferCode = some code) :
    ∃ pulled, (term.reindex sub).inferCode = some pulled ∧
      family.codes.denote pulled = family.restrict (family.codes.denote code) sub := by
  rw [Term.inferCode_exact, Option.map_eq_some_iff] at accepted
  obtain ⟨field, found, rfl⟩ := accepted
  obtain ⟨next, read, same⟩ := term.infer_reindex sub found
  exact ⟨next.code, by rw [Term.inferCode_exact, read]; rfl, same⟩

def Term.compile (term : Term family d) : Option (CheckedKanJudgement.AcceptedJudgement family.context.family family.type d) :=
  term.infer.map fun field =>
    ⟨family.context.denote (family.codes.encode field.code), family.codes.denote field.code,
      RecursiveKanJudgements.compileField family.formation field⟩

theorem Term.compile_accepted (term : Term family d) :
    term.compile.isSome = true ↔ term.inferCode.isSome = true := by
  rw [Term.compile, Term.inferCode_exact, Option.isSome_map, Option.isSome_map]

/-- An actual dependent product and its reification at application.
The finite comparison for the argument's base is derived from the two
existing encodings into the common context language. -/
structure PiPresentation (domain : Family) where
  codomain : Small domain.type.family.total
  formation : FormationCompiler.Derivation domain.type.family.total codomain
  outputs : Codes domain.codes.language codomain
  outputKernel : Kernel outputs
  functions : Codes domain.context (domain.type.pi codomain)
  functionKernel : Kernel functions
  application : {d : Nat} → (fn : functions.Code d) → (arg : domain.Code d) →
    domain.type.family.projection.apply (domain.codes.denote arg) = (functions.denote fn).1 → outputs.Code d
  application_sound : ∀ {d : Nat} (fn : functions.Code d) (arg : domain.Code d)
    (atBase : domain.type.family.projection.apply (domain.codes.denote arg) = (functions.denote fn).1),
    outputs.denote (application fn arg atBase) =
      DependentProduct.evaluate (functions.denote fn) (domain.codes.denote arg) atBase

namespace PiPresentation

variable {domain : Family} (presentation : PiPresentation domain)

abbrev functionFamily : Family :=
  ⟨domain.context, domain.type.pi presentation.codomain, .pi domain.formation presentation.formation,
    presentation.functions, presentation.functionKernel⟩

abbrev resultFamily : Family :=
  ⟨domain.codes.language, presentation.codomain, presentation.formation, presentation.outputs, presentation.outputKernel⟩

/-- Operands from recursive inference can be applied in the actual
dependent codomain, with the base premise checked on the written codes. -/
def rule : Binary presentation.functionFamily domain presentation.resultFamily where
  valid fn arg := domain.type.family.projection.apply arg = fn.1
  check fn arg := domain.context.equal (domain.codes.encode arg) (presentation.functions.encode fn)
  check_iff fn arg := by
    change domain.context.equal (domain.codes.encode arg) (presentation.functions.encode fn) = true ↔ _
    rw [domain.context.equal_iff, domain.codes.sound, presentation.functions.sound]
    rfl
  evaluate fn arg ready := DependentProduct.evaluate fn arg ready
  code := presentation.application
  sound := presentation.application_sound
  valid_restrict {d e fn arg} ready sub :=
    (domain.type.family.projection.natural arg sub).symm.trans
      (congrArg (fun point => domain.context.family.restrict point sub) ready)
  natural ready sub := DependentProduct.evaluate_natural _ _ ready sub _

/-- The member inferred by the registered application is in the
specific fibre above the actual inferred argument. -/
theorem application_fibre (fn : presentation.functionFamily.Field d) (arg : domain.Field d)
    (ready : presentation.rule.valid (presentation.functions.denote fn.code) (domain.codes.denote arg.code)) :
    presentation.codomain.family.projection.apply
      (presentation.outputs.denote (presentation.rule.finish fn arg ready).code) = domain.codes.denote arg.code := by
  change presentation.codomain.family.projection.apply
      (presentation.outputs.denote (presentation.application fn.code arg.code ready)) = _
  let atBase : domain.type.family.projection.apply (domain.codes.denote arg.code) =
      (presentation.functions.denote fn.code).1 := ready
  exact (congrArg presentation.codomain.family.projection.apply
    (presentation.application_sound fn.code arg.code atBase)).trans
    (DependentProduct.evaluate_at _ _ atBase)

end PiPresentation
namespace Example

open AnnotatedJudgementCheck (terminalLanguage)

private abbrev discreteType (a : Type) : Small terminalLanguage.family where
  family :=
    { fibre := fun _ => a
      restrict := fun value _ => value
      identity := fun _ => HEq.rfl
      compose := fun _ _ _ => HEq.rfl
      congruent := by intros; exact HEq.rfl }
  kan :=
    { compose box _ := box.cap
      atUpper box _ := Unit.ext _ _
      natural _ _ _ := by intros; apply Sigma.ext (Unit.ext _ _); exact HEq.rfl
      full box _ active := (box.lower CubeSub.identity active).symm }

private abbrev discreteCodes (a : Type) [BEq a] [LawfulBEq a] :
    Codes terminalLanguage (discreteType a) where
  Code _ := a
  denote value := ⟨(), value⟩
  rename value _ := value
  rename_denote value sub := rfl
  equal first next := first == next
  equal_iff first next := by
    rw [beq_iff_eq]
    exact ⟨fun equal => equal ▸ rfl, fun equal => congrArg Sigma.snd equal⟩
  encode _ := ()
  sound _ := rfl

abbrev discreteFamily (a : Type) [BEq a] [LawfulBEq a] : Family :=
  ⟨terminalLanguage, discreteType a, .given (discreteType a), discreteCodes a,
    ⟨fun box _ => box.cap, fun _ _ => rfl⟩⟩

private abbrev boolFamily := discreteFamily Bool
private abbrev natFamily := discreteFamily Nat

private def positive (flag : Bool) : Nat := if flag then 2 else 0

private def seed : Unary boolFamily natFamily where
  value := ⟨fun member => ⟨(), positive member.2⟩, fun _ _ => rfl⟩
  code := positive
  sound _ := rfl

private def applyStep (flag : Bool) (value : Nat) : Nat := if flag then value+1 else value

private def guardedStep : Binary boolFamily natFamily natFamily where
  valid flag amount := (flag.2 : Bool) = decide (0 < (amount.2 : Nat))
  check flag amount := (flag : Bool) == decide (0 < (amount : Nat))
  check_iff _ _ := beq_iff_eq
  evaluate flag amount _ := ⟨(), applyStep flag.2 amount.2⟩
  code flag amount _ := applyStep flag amount
  sound _ _ _ := rfl
  valid_restrict ready _ := ready
  natural _ _ := rfl

private def flag : Term boolFamily d := .compose () (.given true) (.cons .top (.given true) .nil)

private def inner (wrong : Bool) : Term natFamily d :=
  .binary guardedStep flag (if wrong then .given (0 : Nat) else .unary seed flag)

private def nested (wrong : Bool) : Term natFamily 1 :=
  .compose () (inner false) (.cons (.literal 0 true) (inner wrong) .nil)

#guard ((nested false).inferCode : Option Nat) == some 3
#guard ((nested false).compile).isSome
#guard (nested true).inferCode.isNone

end Example
end NatCubical.Glue.Sections.ComposedKanInference
