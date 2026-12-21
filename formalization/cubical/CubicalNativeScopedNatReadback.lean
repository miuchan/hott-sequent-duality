import CubicalNativeRecursiveNatTerms
import CubicalOpenNatCodeComparison

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Scoped

open FormationCompiler (Comparison Derivation)
open OpenNatElimination (Source SourceEnv Normal Neutral bind)
open RecursiveAnnotatedNat (Affine Environment)

private theorem terminalComposite {old new : Presheaf.{0}} (change : Map new old) :
    change.thenMap (terminalMap old) = terminalMap new :=
  Map.equal_of_apply_eq (fun _ => rfl)

/-- Compare a pulled Nat with the Nat formed directly in the new context,
with the actual chosen Kan data. -/
def pulledNat {old new : Presheaf.{0}} (change : Map new old) :
    Comparison ((natural old).reindex change) (natural new) (Map.identityMap new) :=
  Eq.rec (motive := fun map _ => Comparison ((natural old).reindex change)
    (PresheafNat.fibrantNat.reindex map) (Map.identityMap new))
    (flattenPullback PresheafNat.fibrantNat (terminalMap old) change) (terminalComposite change)

private theorem pulledNat_number {old new : Presheaf.{0}} (change : Map new old)
    {d : Nat} (point : ((natural old).reindex change).family.total.At d) :
    ((pulledNat change).identityIso.forward.value.apply point).2 = (point.2 : Nat) := by
  have unchanged {first next : Map new PresheafNat.terminal} (same : first = next)
      (compare : Comparison ((natural old).reindex change)
        (PresheafNat.fibrantNat.reindex first) (Map.identityMap new)) :
      ((same ▸ compare : Comparison ((natural old).reindex change)
        (PresheafNat.fibrantNat.reindex next) (Map.identityMap new)).map.value.apply point).2 =
        (compare.map.value.apply point).2 := by
    cases same
    rfl
  let canonical := flattenPullback PresheafNat.fibrantNat (terminalMap old) change
  have original := congrArg (fun (f : Map ((natural old).reindex change).family.total
      PresheafNat.fibrantNat.family.total) => (f.apply point).2)
    (flattenPullback_projects PresheafNat.fibrantNat (terminalMap old) change)
  have literal : (canonical.map.value.apply point).2 = (point.2 : Nat) := original
  exact (congrArg (fun (out : (natural new).family.total.At d) => (out.2 : Nat))
    ((pulledNat change).identityIso_forward point)).trans
      ((unchanged (terminalComposite change) canonical).trans literal)

structure Read {c : Presheaf.{0}} {n : Nat} (scope : Telescope c n) where
  value : Section (natural c)
  proof : NativeJudgement true scope value

namespace Read

variable {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n}

def number (term : Read scope) (site : c.At d) : Nat :=
  (term.value.member.apply site).2

def canonicalProof (term : Read scope) : NativeCutProof scope :=
  pack (.convert (naturalForm c) (FibrantIso.identity _) term.proof)

theorem canonicalProof_reads (term : Read scope) :
    term.canonicalProof.inferredMember = InferredMember.mk (natural c) term.value (naturalForm c) := by
  apply congrArg (fun term => InferredMember.mk (natural c) term (naturalForm c))
  exact section_eq_of_member (Map.equal_of_apply_eq fun _ => rfl)

def zero (scope : Telescope c n) : Read scope :=
  ⟨DependentNat.zero, zeroProof scope⟩

def successor (term : Read scope) : Read scope :=
  ⟨DependentNat.successor term.value, successorProof scope term.value⟩

def pull {new : Presheaf.{0}} {k : Nat} (target : Telescope new k)
    {change : Map new c} (cut : MixedSubstitution.Code new scope change) (term : Read scope) : Read target :=
  ⟨DependentPiSigma.convert (pulledNat change).identityIso (term.value.pull change),
    .convert (naturalForm new) (pulledNat change).identityIso (.substitute rfl cut term.proof)⟩

theorem pull_number {new : Presheaf.{0}} {k : Nat} (target : Telescope new k)
    {change : Map new c} (cut : MixedSubstitution.Code new scope change) (term : Read scope) (site : new.At d) :
    (term.pull target cut).number site = term.number (change.apply site) := by
  exact pulledNat_number change ((term.value.pull change).member.apply site)

def last (scope : Telescope c n) : Read (.term scope (natural c)) :=
  let drop := (natural c).family.projection
  ⟨DependentPiSigma.convert (pulledNat drop).identityIso (variableSection (.term scope (natural c)) 0),
    .convert (naturalForm _) (pulledNat drop).identityIso (.variable (.term scope (natural c)) 0)⟩

theorem last_number (scope : Telescope c n) (point : (natural c).family.total.At d) :
    (last scope).number point = (point.2 : Nat) :=
  pulledNat_number (natural c).family.projection ((variableSection (.term scope (natural c)) 0).member.apply point)

def offset (term : Read scope) : Nat → Read scope
  | 0 => term
  | n+1 => (offset term n).successor

theorem offset_number (term : Read scope) (site : c.At d) (shift : Nat) :
    (term.offset shift).number site = term.number site + shift := by
  induction shift with
  | zero => rfl
  | succ shift ih => exact congrArg Nat.succ ih

private def select {old : Presheaf.{0}} (change : Map c old) (term : Read scope) :
    Section ((natural old).reindex change) :=
  DependentPiSigma.convert (CutFreeJudgement.reverseIso (pulledNat change).identityIso) term.value

private theorem select_number {old : Presheaf.{0}} (change : Map c old) (term : Read scope) (site : c.At d) :
    ((select change term).member.apply site).2 = term.number site := by
  refine (pulledNat_number change ((select change term).member.apply site)).symm.trans ?_
  exact congrArg (fun (value : (natural c).family.total.At d) => (value.2 : Nat))
    ((pulledNat change).identityIso.forward_backward (term.value.member.apply site))

abbrev loopType (c : Presheaf.{0}) := natural (natural c).family.total

abbrev loopScope (scope : Telescope c n) := stepScope scope (loopType c)

private def methods (atZero : Read scope) (atStep : Read (loopScope scope)) : Methods (loopType c) :=
  ⟨select DependentNat.zero.member atZero, select (stepIndex (loopType c)) atStep⟩

def recursion (input atZero : Read scope) (atStep : Read (loopScope scope)) : Read scope :=
  let m := methods atZero atStep
  let form := naturalForm (natural c).family.total
  let result := DependentPiSigma.application (DependentPiSigma.lambda m.recursor) input.value
  ⟨DependentPiSigma.convert (pulledNat input.value.member).identityIso result,
    .convert (naturalForm c) (pulledNat input.value.member).identityIso (eliminateProof form m input.proof)⟩

private theorem method_number (atZero : Read scope) (atStep : Read (loopScope scope)) (site : c.At d) (value : Nat) :
    (methods atZero atStep).evaluate site value =
      Nat.rec (atZero.number site) (fun p r => atStep.number ⟨⟨site, p⟩, r⟩) value := by
  induction value with
  | zero => exact select_number DependentNat.zero.member atZero site
  | succ value ih =>
    change _ = atStep.number ⟨⟨site, value⟩, Nat.rec (atZero.number site)
      (fun p r => atStep.number ⟨⟨site, p⟩, r⟩) value⟩
    rw [← ih]
    exact select_number (stepIndex (loopType c)) atStep ⟨⟨site, value⟩, (methods atZero atStep).evaluate site value⟩

theorem rec_number (input atZero : Read scope) (atStep : Read (loopScope scope)) (site : c.At d) :
    (recursion input atZero atStep).number site =
      Nat.rec (atZero.number site) (fun p r => atStep.number ⟨⟨site, p⟩, r⟩) (input.number site) := by
  let m := methods atZero atStep
  have same : DependentPiSigma.application (DependentPiSigma.lambda m.recursor) input.value =
      m.eliminate input.value := section_eq_of_member (pi_beta m.recursor input.value)
  unfold recursion number
  dsimp only
  rw [same]
  refine (pulledNat_number input.value.member ((m.eliminate input.value).member.apply site)).trans ?_
  have project := congrArg (fun (point : (loopType c).family.total.At d) => (point.2 : Nat))
    (Section.recover_value (Comparison.canonical (loopType c) input.value.member)
      (m.recursor.along input.value.member) site)
  refine project.trans ((method_number atZero atStep (input.value.member.apply site).1 _).trans ?_)
  let run (parameter : c.At d) : Nat := Nat.rec (atZero.number parameter)
    (fun p r => atStep.number ⟨⟨parameter, p⟩, r⟩) (input.number site)
  exact congrArg run (input.value.indexed site)

end Read

abbrev Slots {c : Presheaf.{0}} {n : Nat} (scope : Telescope c n) (variables : Nat) :=
  Fin variables → Read scope

namespace Slots

variable {c : Presheaf.{0}} {n variables : Nat} {scope : Telescope c n}

def interpret (slots : Slots scope variables) (site : c.At d) : Environment variables :=
  fun index => (slots index).number site

/-- Extend with actual typed declarations and move all old operands along
both projections. The recursive result is the most recent declaration. -/
def lift (slots : Slots scope variables) : Slots (Read.loopScope scope) (variables + 2) :=
  let lower := (Read.loopType c).family.projection
  let older := lower.thenMap (natural c).family.projection
  bind (fun i => (slots i).pull (Read.loopScope scope) (MixedSubstitution.Code.factor scope older))
    ((Read.last scope).pull (Read.loopScope scope) (MixedSubstitution.Code.factor (.term scope (natural c)) lower))
    (Read.last (.term scope (natural c)))

theorem lift_interpret (slots : Slots scope variables) (site : c.At d) (p r : Nat) :
    slots.lift.interpret ⟨⟨site, p⟩, r⟩ = bind (slots.interpret site) p r := by
  funext i
  refine Fin.cases (Read.last_number (.term scope (natural c)) _) (Fin.cases ?_ (fun old => ?_)) i
  · exact (Read.pull_number _ _ _ _).trans (Read.last_number scope _)
  · exact Read.pull_number _ _ (slots old) _

end Slots

variable {c : Presheaf.{0}} {n variables : Nat} {scope : Telescope c n}

private def emitAffine (slots : Slots scope variables) : Affine variables → Read scope
  | .constant value => (Read.zero scope).offset value
  | .shifted index value => (slots index).offset value

private theorem emitAffine_number (slots : Slots scope variables) (site : c.At d) (form : Affine variables) :
    (emitAffine slots form).number site = form.eval (slots.interpret site) := by
  cases form with
  | constant value => exact ((Read.zero scope).offset_number site value).trans (Nat.zero_add value)
  | shifted index value => exact (slots index).offset_number site value

/-- Elaborate the actual scoped symbolic Nat grammar to native proofs.
The two methods are compiled in their own telescopes. Certified affine
nodes use the symbolic checker's cap read; their written box checks remain
on the original source node. -/
def emit : {variables : Nat} → (source : Source d variables) → {c : Presheaf.{0}} → {n : Nat} →
    {scope : Telescope c n} → Slots scope variables → Read scope
  | _, .var index, _, _, _, slots => slots index
  | _, .zero, _, _, scope, _ => Read.zero scope
  | _, .succ child, _, _, _, slots => (emit child slots).successor
  | _, .annotated box _, _, _, _, slots => emitAffine slots box.affineRead
  | _, .eliminate input atZero atStep, _, _, _, slots =>
    Read.recursion (emit input slots) (emit atZero slots) (emit atStep slots.lift)

theorem emit_number : ∀ {variables} (source : Source d variables) {c : Presheaf.{0}} {n : Nat}
    {scope : Telescope c n} (slots : Slots scope variables) {e : Nat} (site : c.At e),
    (emit source slots).number site = source.eval (slots.interpret site)
  | _, .var _, _, _, _, _, _, _ => rfl
  | _, .zero, _, _, _, _, _, _ => rfl
  | _, .succ child, _, _, _, slots, _, site => congrArg Nat.succ (emit_number child slots site)
  | _, .annotated box _, _, _, _, slots, _, site =>
    (emitAffine_number slots site _).trans (box.affineRead_eval _)
  | _, .eliminate input atZero atStep, _, _, _, slots, _, site => by
    rw [emit, Read.rec_number, Source.eval, emit_number atZero, emit_number input]
    have method (p r : Nat) : (emit atStep slots.lift).number ⟨⟨site, p⟩, r⟩ =
        atStep.eval (bind (slots.interpret site) p r) :=
      (emit_number atStep slots.lift ⟨⟨site, p⟩, r⟩).trans (congrArg atStep.eval (slots.lift_interpret site p r))
    let run (step : Nat → Nat → Nat) : Nat :=
      Nat.rec (atZero.eval (slots.interpret site)) step (input.eval (slots.interpret site))
    exact congrArg run (funext fun p => funext (method p))

theorem Read.same_observation {first next : Read scope} (same : ∀ {d} (site : c.At d),
    first.number site = next.number site) : first.canonicalProof.inferredMember = next.canonicalProof.inferredMember := by
  rw [first.canonicalProof_reads, next.canonicalProof_reads]
  apply congrArg (fun value => InferredMember.mk (natural c) value (naturalForm c))
  apply section_eq_of_member
  apply Map.equal_of_apply_eq
  intro d site
  exact Sigma.ext ((first.value.indexed site).trans (next.value.indexed site).symm) (heq_of_eq (same site))

/-- Emit the quoted hereditary normal form, including stopped recursive
calls. The new certificate agrees in its whole section and formation
with an independent emission of the original open source. -/
theorem emit_normal_reads (source : Source d variables) (slots : Slots scope variables) :
    (emit (source.normalize.quote d) slots).canonicalProof.inferredMember =
      (emit source slots).canonicalProof.inferredMember := by
  apply Read.same_observation
  intro e site
  rw [emit_number, emit_number, Normal.eval_quote, source.normalize_sound]

/-- A substitution computed by hereditary re-evaluation can be
checked by independently reading the written substituted source. -/
theorem emit_substitution_reads {a b : Nat} (source : Source d a) (arguments : SourceEnv d a b)
    (slots : Slots scope b) :
    (emit ((source.normalize.substitute (fun name => (arguments name).normalize)).quote d) slots).canonicalProof.inferredMember =
      (emit (source.plug arguments) slots).canonicalProof.inferredMember := by
  have normalizes := source.normalize_plug arguments (Normal.variable : OpenNatElimination.NormalEnv b b)
  change (source.plug arguments).normalize = source.normalizeWith (fun name => (arguments name).normalize) at normalizes
  rw [source.normalize_substitute, ← normalizes]
  exact emit_normal_reads _ slots

/-- Re-emitting after a change of the written cube context keeps the
same complete native read over the chosen ordinary slot proofs. -/
theorem emit_reindex_reads (source : Source d variables) (sub : BoundSides.CubeSub d e)
    (slots : Slots scope variables) :
    (emit (source.reindex sub) slots).canonicalProof.inferredMember =
      (emit source slots).canonicalProof.inferredMember := by
  rw [← emit_normal_reads (source.reindex sub) slots, ← emit_normal_reads source slots]
  apply Read.same_observation
  intro size site
  rw [emit_number, emit_number, Normal.eval_quote, Normal.eval_quote, source.normalize_reindex]

/-- Structural movement of every actual checked slot agrees with
pulling back the combined scoped term. Each moved operand is derived
by the mixed cut and the corresponding whole Nat family comparison. -/
theorem emit_pull_reads (source : Source d variables) (slots : Slots scope variables)
    {new : Presheaf.{0}} {k : Nat} (target : Telescope new k) {change : Map new c}
    (cut : MixedSubstitution.Code new scope change) :
    ((emit source slots).pull target cut).canonicalProof.inferredMember =
      (emit source (fun name => (slots name).pull target cut)).canonicalProof.inferredMember := by
  apply Read.same_observation
  intro e site
  rw [Read.pull_number, emit_number, emit_number]
  apply congrArg source.eval
  funext name
  exact (Read.pull_number target cut (slots name) site).symm

theorem emit_conversion_replays {first next : Source d variables} (slots : Slots scope variables)
    (same : NormalCodeComparison.OpenNat.checkSource first next = true) :
    NativeCutProof.SymmetricConversion NativeCutProof.NativeWithCutSpecialization
      (emit first slots).canonicalProof (emit next slots).canonicalProof := by
  apply NativeCutProof.symmetricCutSpecialization_iff_unital.mpr
  apply congrArg InferredMember.unital
  apply Read.same_observation
  intro e site
  rw [emit_number, emit_number]
  exact NormalCodeComparison.OpenNat.checkSource_sound first next same (slots.interpret site)
end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Scoped
