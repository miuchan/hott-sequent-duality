import CubicalNativeDependentNatRules

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat

open FormationCompiler (Comparison Derivation)
open ScheduledRussellProducts (Small)

variable {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
  {host : Host} {motive : Small (natural c).family.total}

abbrev stepScope (scope : Telescope c n) (motive : Small (natural c).family.total) :=
  Telescope.term (Telescope.term scope (natural c)) motive

abbrev stepDecls (decls : VariableDeclarations scope) (form : Derivation _ motive) :=
  (decls.termExtension (naturalForm c)).termExtension form

def zeroProof (scope : Telescope c n) : NativeJudgement true scope zero :=
  .supplied (naturalForm c) zero

def successorProof (scope : Telescope c n) (arg : Section (natural c)) :
    NativeJudgement true scope (successor arg) :=
  .supplied (naturalForm c) (successor arg)

def eliminateProof (form : Derivation _ motive) (methods : Methods motive) {arg : Section (natural c)}
    (argProof : NativeJudgement true scope arg) :
    NativeJudgement true scope (application (DependentPiSigma.lambda methods.recursor) arg) :=
  .apply form (.lambda (naturalForm c) (.supplied form methods.recursor)) argProof

private theorem eliminate_read (methods : Methods motive) (arg : Section (natural c)) :
    application (DependentPiSigma.lambda methods.recursor) arg = methods.eliminate arg :=
  section_eq_of_member (pi_beta methods.recursor arg)

def zeroReduct (form : Derivation _ motive)
    {member : Section (motive.reindex (zero (c := c)).member)}
    (proof : NativeJudgement true scope member) : NativeCutProof scope :=
  pack (.convert (.pull form zero.member) (FibrantIso.identity _) proof)

private theorem convert_identity {base : Presheaf.{0}} {type : Small base}
    (member : Section type) : DependentPiSigma.convert (FibrantIso.identity type) member = member :=
  section_eq_of_member (Map.equal_of_apply_eq fun _ => rfl)

theorem zeroBeta_exact (form : Derivation _ motive) (methods : Methods motive)
    (methodProof : NativeJudgement true scope methods.atZero) :
    (pack (eliminateProof form methods (zeroProof scope))).inferredMember = (zeroReduct form methodProof).inferredMember :=
  congrArg (fun member => InferredMember.mk _ member (.pull form zero.member))
    ((eliminate_read methods zero).trans (methods.zero_beta.trans (convert_identity methods.atZero).symm))

private def successorProjection (methods : Methods motive) (arg : Section (natural c)) :
    Comparison ((motive.reindex (stepIndex motive)).reindex (methods.successorSubstitution arg))
      motive (successor arg).member :=
  methods.successorSubstitution_step arg ▸ successiveProjection motive (stepIndex motive)
    (methods.successorSubstitution arg)

def successorFrame (methods : Methods motive) (arg : Section (natural c)) :
    Comparison ((motive.reindex (stepIndex motive)).reindex (methods.successorSubstitution arg))
      (motive.reindex (successor arg).member) (Map.identityMap c) :=
  (Comparison.canonical motive (successor arg).member).compareAlong (successorProjection methods arg)

private theorem successorFrame_projects (methods : Methods motive) (arg : Section (natural c)) :
    (successorFrame methods arg).map.value.thenMap (motive.family.reindexFamilyMap (successor arg).member).value =
      (successiveProjection motive (stepIndex motive) (methods.successorSubstitution arg)).map.value := by
  have unchanged {base first : Presheaf.{0}} {a b : Map base first}
      (same : a = b) {T : Small base} {A : Small first} (exhibit : Comparison T A a) :
      (same ▸ exhibit : Comparison T A b).map.value = exhibit.map.value := by
    cases same
    rfl
  exact (Comparison.compareAlong_totalMap (change := Map.identityMap c)
    (Comparison.canonical motive (successor arg).member) (successorProjection methods arg)).trans
      (unchanged (methods.successorSubstitution_step arg) _)

/-- The successor reduct retains the actual step derivation and the
two-variable cut whose components are the predecessor and recursive result. -/
def successorReduct (form : Derivation _ motive) (methods : Methods motive) (arg : Section (natural c))
    (stepProof : NativeJudgement true (stepScope scope motive) methods.atStep) : NativeCutProof scope :=
  let cut := MixedSubstitution.Code.factor (stepScope scope motive) (methods.successorSubstitution arg)
  pack (.convert (.pull form (successor arg).member) (successorFrame methods arg).identityIso
    (.substitute rfl cut stepProof))

private theorem successor_member (methods : Methods motive) (arg : Section (natural c)) :
    methods.eliminate (successor arg) =
      DependentPiSigma.convert (successorFrame methods arg).identityIso
        (methods.atStep.pull (methods.successorSubstitution arg)) := by
  let cut := methods.successorSubstitution arg
  let frame := successorFrame methods arg
  let selected := (successor arg).member
  let project := (motive.family.reindexFamilyMap selected).value
  let left := methods.eliminate (successor arg)
  let right := DependentPiSigma.convert frame.identityIso (methods.atStep.pull cut)
  change left = right
  apply section_eq_of_member
  apply Map.equal_of_apply_eq
  intro d site
  have projects : project.apply (right.member.apply site) = (Methods.project methods.atStep).apply (cut.apply site) := by
    have composite := congrArg
      (fun (map : Map ((motive.reindex (stepIndex motive)).reindex cut).family.total motive.family.total) =>
        map.apply ((methods.atStep.pull cut).member.apply site))
      (successorFrame_projects methods arg)
    exact (congrArg project.apply (frame.identityIso_forward ((methods.atStep.pull cut).member.apply site))).trans
      (composite.trans (congrArg (motive.family.reindexFamilyMap (stepIndex motive)).value.apply
        (Section.recover_value (Comparison.canonical (motive.reindex (stepIndex motive)) cut)
          (methods.atStep.along cut) site)))
  apply (motive.family.reindexLift selected).ext
  · exact (left.indexed site).trans (right.indexed site).symm
  · exact (congrArg (fun (map : Map c motive.family.total) => map.apply site)
      (methods.successor_beta_total arg)).trans projects.symm

/-- The native β comparison includes the selected formation and the
actual member after cut and conversion of the successor method. -/
theorem successorBeta_exact (form : Derivation _ motive) (methods : Methods motive) {arg : Section (natural c)}
    (stepProof : NativeJudgement true (stepScope scope motive) methods.atStep) :
    (pack (eliminateProof form methods (successorProof scope arg))).inferredMember =
      (successorReduct form methods arg stepProof).inferredMember :=
  congrArg (fun member => InferredMember.mk _ member (.pull form (successor arg).member))
    ((eliminate_read methods (successor arg)).trans (successor_member methods arg))

/-- The natural-number rules accept the preceding recursive system
derivations as operands and allow nested uses of the natural-number rules.
The two reduct rules retain the subderivation being cut or retagged. -/
inductive NatTerm (host : Host) : {c : Presheaf.{0}} → {n : Nat} →
    (scope : Telescope c n) → VariableDeclarations scope → NativeCutProof scope → Type 1
  | base {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
      {proof : NativeCutProof scope} (written : Term host scope decls proof) : NatTerm host scope decls proof
  | zero {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope} :
      NatTerm host scope decls (pack (zeroProof scope))
  | successor {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
      {arg : Section (natural c)} {proof : NativeJudgement true scope arg}
      (child : NatTerm host scope decls (pack proof)) : NatTerm host scope decls (pack (successorProof scope arg))
  | eliminate {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
      {motive : Small (natural c).family.total} (form : Derivation _ motive) {methods : Methods motive}
      {zeroMethod : NativeJudgement true scope methods.atZero}
      {stepMethod : NativeJudgement true (stepScope scope motive) methods.atStep}
      {value : Section (natural c)} {valueProof : NativeJudgement true scope value}
      (atZero : NatTerm host scope decls (pack zeroMethod))
      (atStep : NatTerm host (stepScope scope motive) (stepDecls decls form) (pack stepMethod))
      (scrutinee : NatTerm host scope decls (pack valueProof)) :
      NatTerm host scope decls (pack (eliminateProof form methods valueProof))
  | retagZero {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
      {motive : Small (natural c).family.total} (form : Derivation _ motive)
      {value : Section (motive.reindex (zero (c := c)).member)} {proof : NativeJudgement true scope value}
      (written : NatTerm host scope decls (pack proof)) : NatTerm host scope decls (zeroReduct form proof)
  | cutStep {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
      {motive : Small (natural c).family.total} (form : Derivation _ motive) (methods : Methods motive)
      (arg : Section (natural c)) {proof : NativeJudgement true (stepScope scope motive) methods.atStep}
      (written : NatTerm host (stepScope scope motive) (stepDecls decls form) (pack proof)) :
      NatTerm host scope decls (successorReduct form methods arg proof)
  | cut {old new : Presheaf.{0}} {n k : Nat} {scope : Telescope old n} {decls : VariableDeclarations scope}
      {change : Map new old} (target : Telescope new k) (targetDecls : VariableDeclarations target)
      (substitution : MixedSubstitution.Code new scope change) {proof : NativeCutProof scope}
      (written : NatTerm host scope decls proof) :
      NatTerm host target targetDecls (proof.underSubstitution target substitution)

def NatTerm.lower {proof : NativeCutProof scope} (_ : NatTerm host scope decls proof) : SurfaceReading scope :=
  proof.normalReading

theorem NatTerm.lower_reads {proof : NativeCutProof scope} (term : NatTerm host scope decls proof) :
    term.lower.inferredMember = proof.inferredMember := by
  change proof.proof.normalizeCuts.quoteDecorated.inferredMember = proof.inferredMember
  exact proof.proof.normalizeCuts.quoteDecorated_member.trans
    (congrArg (InferredMember.mk proof.type proof.member) proof.proof.normalizeCuts_formation)

/-- Independent source equality adds the two primitive β rules,
constructor congruence and reindexing of an already formed equation. -/
inductive NatEquation (host : Host) : {c : Presheaf.{0}} → {n : Nat} →
    {scope : Telescope c n} → {decls : VariableDeclarations scope} → {left right : NativeCutProof scope} →
    NatTerm host scope decls left → NatTerm host scope decls right → Prop
  | base {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
      {left right : NativeCutProof scope} {a : Term host scope decls left} {b : Term host scope decls right}
      (same : Equation host a b) : NatEquation host (.base a) (.base b)
  | refl {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
      {proof : NativeCutProof scope} (term : NatTerm host scope decls proof) : NatEquation host term term
  | symm {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
      {left right : NativeCutProof scope} {a : NatTerm host scope decls left} {b : NatTerm host scope decls right} :
      NatEquation host a b → NatEquation host b a
  | trans {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
      {left middle right : NativeCutProof scope} {a : NatTerm host scope decls left}
      {b : NatTerm host scope decls middle} {d : NatTerm host scope decls right} :
      NatEquation host a b → NatEquation host b d → NatEquation host a d
  | successor {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
      {first next : Section (natural c)} {left : NativeJudgement true scope first}
      {right : NativeJudgement true scope next}
      {a : NatTerm host scope decls (pack left)} {b : NatTerm host scope decls (pack right)}
      (same : NatEquation host a b) : NatEquation host (.successor a) (.successor b)
  | eliminate {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
      {motive : Small (natural c).family.total} (form : Derivation _ motive)
      {first next : Methods motive} {a b : Section (natural c)}
      {zeroFirst : NativeJudgement true scope first.atZero}
      {zeroNext : NativeJudgement true scope next.atZero}
      {stepFirst : NativeJudgement true (stepScope scope motive) first.atStep}
      {stepNext : NativeJudgement true (stepScope scope motive) next.atStep}
      {argFirst : NativeJudgement true scope a} {argNext : NativeJudgement true scope b}
      {leftZero : NatTerm host scope decls (pack zeroFirst)} {rightZero : NatTerm host scope decls (pack zeroNext)}
      {leftStep : NatTerm host (stepScope scope motive) (stepDecls decls form) (pack stepFirst)}
      {rightStep : NatTerm host (stepScope scope motive) (stepDecls decls form) (pack stepNext)}
      {leftArg : NatTerm host scope decls (pack argFirst)} {rightArg : NatTerm host scope decls (pack argNext)}
      (zeros : NatEquation host leftZero rightZero) (steps : NatEquation host leftStep rightStep)
      (args : NatEquation host leftArg rightArg) :
      NatEquation host (.eliminate (methods := first) form leftZero leftStep leftArg)
        (.eliminate (methods := next) form rightZero rightStep rightArg)
  | zeroBeta {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
      {motive : Small (natural c).family.total} (form : Derivation _ motive) {methods : Methods motive}
      {zeroMethod : NativeJudgement true scope methods.atZero}
      {stepMethod : NativeJudgement true (stepScope scope motive) methods.atStep}
      (atZero : NatTerm host scope decls (pack zeroMethod))
      (atStep : NatTerm host (stepScope scope motive) (stepDecls decls form) (pack stepMethod)) :
      NatEquation host (.eliminate (methods := methods) form atZero atStep .zero) (.retagZero form atZero)
  | successorBeta {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
      {motive : Small (natural c).family.total} (form : Derivation _ motive) {methods : Methods motive}
      {zeroMethod : NativeJudgement true scope methods.atZero}
      {stepMethod : NativeJudgement true (stepScope scope motive) methods.atStep}
      {arg : Section (natural c)} {argProof : NativeJudgement true scope arg}
      (atZero : NatTerm host scope decls (pack zeroMethod))
      (atStep : NatTerm host (stepScope scope motive) (stepDecls decls form) (pack stepMethod))
      (written : NatTerm host scope decls (pack argProof)) :
      NatEquation host (.eliminate (methods := methods) form atZero atStep (.successor written))
        (.cutStep form methods arg atStep)
  | cut {old new : Presheaf.{0}} {n k : Nat} {scope : Telescope old n} {decls : VariableDeclarations scope}
      {change : Map new old} (target : Telescope new k) (targetDecls : VariableDeclarations target)
      (substitution : MixedSubstitution.Code new scope change) {left right : NativeCutProof scope}
      {a : NatTerm host scope decls left} {b : NatTerm host scope decls right} (same : NatEquation host a b) :
      NatEquation host (.cut target targetDecls substitution a) (.cut target targetDecls substitution b)

private theorem same_section {type : Small c} {first next : Section type}
    {left : NativeJudgement true scope first} {right : NativeJudgement true scope next}
    (same : (pack left).inferredMember.unital = (pack right).inferredMember.unital) : first = next := by
  change InferredMember.mk type first left.formation.unital =
    InferredMember.mk type next right.formation.unital at same
  exact eq_of_heq ((InferredMember.mk.injEq ..).mp same).2.1

private theorem methods_eq {F G : Methods motive} (zeros : F.atZero = G.atZero) (steps : F.atStep = G.atStep) :
    F = G := by
  cases F
  cases G
  cases zeros
  cases steps
  rfl

theorem NatEquation.reads {left right : NativeCutProof scope} {a : NatTerm host scope decls left}
    {b : NatTerm host scope decls right} (equation : NatEquation host a b) :
    left.inferredMember.unital = right.inferredMember.unital := by
  induction equation with
  | base same => exact same.reads
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ first next => exact first.trans next
  | successor _ ih =>
    cases same_section ih
    rfl
  | eliminate form _ _ _ zeros steps args =>
    cases methods_eq (same_section zeros) (same_section steps)
    cases same_section args
    rfl
  | zeroBeta form _ _ => exact congrArg InferredMember.unital (zeroBeta_exact form _ _)
  | successorBeta form _ _ _ => exact congrArg InferredMember.unital (successorBeta_exact form _ _)
  | @cut _ _ _ _ _ _ change _ _ _ _ _ _ _ _ ih =>
    exact InferredMember.onPullback_preserves_unital ih change

theorem NatEquation.replays {left right : NativeCutProof scope} {a : NatTerm host scope decls left}
    {b : NatTerm host scope decls right} (equation : NatEquation host a b) :
    NativeCutProof.SymmetricConversion NativeCutProof.NativeWithCutSpecialization left right :=
  NativeCutProof.symmetricCutSpecialization_iff_unital.mpr equation.reads

theorem NatEquation.cutFree_reads {left right : NativeCutProof scope} {a : NatTerm host scope decls left}
    {b : NatTerm host scope decls right} (equation : NatEquation host a b) :
    a.lower.inferredMember.unital = b.lower.inferredMember.unital := by
  rw [a.lower_reads, b.lower_reads]
  exact equation.reads

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat
