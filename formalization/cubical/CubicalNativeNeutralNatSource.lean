import CubicalNativeSuspendedNatElimination

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Scoped

open FormationCompiler (Comparison Derivation)
open Lexical (SubstitutionContext substitutionComparisonThen)
open ScheduledRussellProducts (Small)

/-- A Nat formation is recognized from the actual selected formation
tree through any finite chain of structural pulls. -/
inductive NaturalOrigin : {c : Presheaf.{0}} → {A : Small c} → Derivation c A → Type 1
  | atom {c : Presheaf.{0}} (parameter : Map c PresheafNat.terminal) :
      NaturalOrigin (.pull (.given PresheafNat.fibrantNat) parameter)
  | pull {old new : Presheaf.{0}} {A : Small old} {form : Derivation old A}
      (origin : NaturalOrigin form) (change : Map new old) : NaturalOrigin (.pull form change)

namespace NaturalOrigin

private theorem terminal_unique {base : Presheaf.{0}} (map : Map base PresheafNat.terminal) :
    map = terminalMap base :=
  Map.equal_of_apply_eq (fun _ => rfl)

private def atTerminal {base : Presheaf.{0}} {type : Small base} {map : Map base PresheafNat.terminal}
    (comparison : Comparison type PresheafNat.fibrantNat map) :
    Comparison type PresheafNat.fibrantNat (terminalMap base) :=
  (terminal_unique map) ▸ comparison

private theorem atTerminal_map {base : Presheaf.{0}} {type : Small base}
    {map : Map base PresheafNat.terminal} (comparison : Comparison type PresheafNat.fibrantNat map) :
    (atTerminal comparison).map.value = comparison.map.value := by
  generalize terminal_unique map = same
  cases same
  rfl

def project {c : Presheaf.{0}} {A : Small c} {form : Derivation c A} (origin : NaturalOrigin form) :
    Comparison A PresheafNat.fibrantNat (terminalMap c) :=
  match origin with
  | .atom parameter => atTerminal (Comparison.canonical PresheafNat.fibrantNat parameter)
  | .pull earlier change => atTerminal (substitutionComparisonThen earlier.project (Comparison.canonical _ change))

theorem project_atom {base : Presheaf.{0}} (parameter : Map base PresheafNat.terminal) :
    (NaturalOrigin.atom parameter).project.map.value = (PresheafNat.fibrantNat.family.reindexFamilyMap parameter).value :=
  atTerminal_map _

theorem project_pull {old new : Presheaf.{0}} {A : Small old} {form : Derivation old A}
    (origin : NaturalOrigin form) (change : Map new old) :
    (origin.pull change).project.map.value =
      (A.family.reindexFamilyMap change).value.thenMap origin.project.map.value :=
  atTerminal_map _

theorem transport_project {c : Presheaf.{0}} {A : Small c} {first next : Derivation c A}
    (same : first = next) (origin : NaturalOrigin first) :
    (same ▸ origin : NaturalOrigin next).project.map.value = origin.project.map.value := by
  cases same
  rfl

end NaturalOrigin

variable {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope} {host : Host}

/-- These are spines written in the original native language. Each
elimination frame keeps its literal operands and arguments. -/
inductive WrittenNeutral : {c : Presheaf.{0}} → {n : Nat} → {scope : Telescope c n} →
    {decls : VariableDeclarations scope} → CutSource scope decls → Prop
  | variable {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
      (index : Fin n) : WrittenNeutral (.variable (decls := decls) index)
  | apply {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
      {head : CutSource scope decls} (arg : CutSource scope decls) :
      WrittenNeutral head → WrittenNeutral (.apply head arg)
  | first {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
      {head : CutSource scope decls} : WrittenNeutral head → WrittenNeutral (.first head)
  | second {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
      {head : CutSource scope decls} : WrittenNeutral head → WrittenNeutral (.second head)
  | pathApply {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
      {head : CutSource scope decls} (position : BoundSides.Dimension scope.dimensionCount) :
      WrittenNeutral head → WrittenNeutral (.pathApply head position)
  | unglue {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
      {head : CutSource scope decls} : WrittenNeutral head → WrittenNeutral (.unglue head)

def asRead (reading : SurfaceReading scope) (origin : NaturalOrigin reading.formation) : Read scope :=
  ⟨DependentPiSigma.convert origin.project.iso reading.member,
    .convert (naturalForm c) origin.project.iso (NativeCutProof.ofReading reading).proof⟩

theorem asRead_number (reading : SurfaceReading scope) (origin : NaturalOrigin reading.formation)
    (site : c.At d) :
    (asRead reading origin).number site = (origin.project.map.value.apply (reading.member.member.apply site)).2 := by
  exact congrArg (fun (point : PresheafNat.fibrantNat.family.total.At d) => (point.2 : Nat))
    (Fibrant.reindexIso_forward_project origin.project.map origin.project.lift origin.project.preserves
      (reading.member.member.apply site))

def pullOrigin (reading : SurfaceReading scope) (origin : NaturalOrigin reading.formation)
    {new : Presheaf.{0}} {k : Nat} (target : Telescope new k) (change : Map new c) :
    NaturalOrigin (reading.pull target change).formation :=
  Eq.rec (motive := fun formed _ => NaturalOrigin formed) (origin.pull change)
    (ParameterDecorated.pull_formation reading.term target change).symm

theorem asRead_pull_exact (reading : SurfaceReading scope) (origin : NaturalOrigin reading.formation)
    {new : Presheaf.{0}} {k : Nat} (target : Telescope new k) {change : Map new c}
    (cut : MixedSubstitution.Code new scope change) :
    (asRead (reading.pull target change) (pullOrigin reading origin target change)).canonicalProof.inferredMember =
      ((asRead reading origin).pull target cut).canonicalProof.inferredMember := by
  apply Read.same_observation
  intro d site
  rw [asRead_number, Read.pull_number, asRead_number]
  have moved := NaturalOrigin.transport_project (ParameterDecorated.pull_formation reading.term target change).symm
    (origin.pull change)
  have projects : (pullOrigin reading origin target change).project.map.value =
      (reading.type.family.reindexFamilyMap change).value.thenMap origin.project.map.value :=
    moved.trans (origin.project_pull change)
  refine (congrArg (fun (map : Map (reading.type.reindex change).family.total PresheafNat.fibrantNat.family.total) =>
    (map.apply ((reading.pull target change).member.member.apply site)).2) projects).trans ?_
  exact congrArg (fun (value : reading.type.family.total.At d) =>
    (origin.project.map.value.apply value).2)
      (Section.recover_value (Comparison.canonical reading.type change) (reading.member.along change) site)

/-- A checked native neutral can be used as one opaque typed operand in
the symbolic Nat evaluator. Its original unannotated syntax, proof,
selected formation and section are all retained in the packet. -/
structure CheckedNeutral (host : Host) (decls : VariableDeclarations scope) where
  written : CutSource scope decls
  spine : WrittenNeutral written
  reading : SurfaceReading scope
  accepts : Derives host written reading
  isNat : NaturalOrigin reading.formation

namespace CheckedNeutral

def slots (term : CheckedNeutral host decls) : Slots scope 1 :=
  fun _ => asRead term.reading term.isNat

def openCode (_ : CheckedNeutral host decls) : OpenNatElimination.Neutral 1 :=
  .var 0

theorem reads (term : CheckedNeutral host decls) :
    CutSource.eliminate host term.written = some term.reading :=
  term.accepts.accepts

theorem cut_reads {ctx : SubstitutionContext} (term : CheckedNeutral host ctx.sourceDecls) :
    CutSource.eliminate host (.cut ctx term.written) = some (term.reading.pull ctx.target ctx.geometry.map) :=
  (Derives.cut (ctx := ctx) term.accepts).accepts

theorem cut_slot_exact {ctx : SubstitutionContext} (term : CheckedNeutral host ctx.sourceDecls) :
    (asRead (term.reading.pull ctx.target ctx.geometry.map)
      (pullOrigin term.reading term.isNat ctx.target ctx.geometry.map)).canonicalProof.inferredMember =
      ((term.slots 0).pull ctx.target (MixedSubstitution.Code.factor ctx.source ctx.geometry.map)).canonicalProof.inferredMember :=
  asRead_pull_exact term.reading term.isNat ctx.target (MixedSubstitution.Code.factor ctx.source ctx.geometry.map)

def suspend (term : CheckedNeutral host decls) {motive : Small (natural c).family.total}
    {form : Derivation _ motive} {methods : Methods motive} (branches : Branches host decls form methods) :
    Suspended host decls form methods 1 :=
  ⟨term.openCode, branches⟩

theorem suspend_reads (term : CheckedNeutral host decls) {motive : Small (natural c).family.total}
    {form : Derivation _ motive} {methods : Methods motive} (branches : Branches host decls form methods) (d : Nat) :
    ((term.suspend branches).reading term.slots d).inferredMember =
      (branches.apply (asRead term.reading term.isNat)).inferredMember :=
  rfl

end CheckedNeutral

namespace FirstNatProjection

variable {body : Small (natural c).family.total}

abbrev sumType (body : Small (natural c).family.total) := (natural c).sigma body

abbrev sumScope (scope : Telescope c n) (body : Small (natural c).family.total) :=
  scope.term (sumType body)

abbrev sumDecls (decls : VariableDeclarations scope) (tail : Derivation _ body) :=
  decls.termExtension (.sigma (naturalForm c) tail)

def written (decls : VariableDeclarations scope) (tail : Derivation _ body) :
    CutSource (sumScope scope body) (sumDecls decls tail) :=
  .first (.variable 0)

private abbrev drop (body : Small (natural c).family.total) :
    Map (sumType body).family.total c :=
  (Map.identityMap (sumType body).family.total).thenMap (sumType body).family.projection

private abbrev movedHead (body : Small (natural c).family.total) :=
  (naturalForm c).rebuild (drop body)

private abbrev movedTail (tail : Derivation _ body) :=
  tail.rebuild (movedHead body).comparison.map.value

private def pairVariable (decls : VariableDeclarations scope) (tail : Derivation _ body) :
    SurfaceReading (sumScope scope body) :=
  (sumDecls decls tail).readVariable 0

private def selectedHead (decls : VariableDeclarations scope) (tail : Derivation _ body) :
    SurfaceReading.SumHead (sumScope scope body) :=
  let exposed := (pairVariable decls tail).expose
  ⟨(movedHead body).value, (movedTail tail).value, (movedHead body).tree, (movedTail tail).tree,
    exposed.member, exposed.term, rfl⟩

private theorem selectsHead (decls : VariableDeclarations scope) (tail : Derivation _ body) :
    (pairVariable decls tail).sumHead = some (selectedHead decls tail) :=
  rfl

/-- The actual unannotated first projection of the most recent Σ
variable compiles via the rebuilt Σ head. The tail family is arbitrary
and may depend on the first Nat member. -/
def checked (host : Host) (decls : VariableDeclarations scope) (tail : Derivation _ body) :
    CheckedNeutral host (sumDecls decls tail) :=
  ⟨written decls tail, .first (.variable 0), (selectedHead decls tail).firstExact,
    .first (.variable (sumDecls decls tail) 0)
      (congrArg (Option.map SurfaceReading.SumHead.firstExact) (selectsHead decls tail)),
    .atom ((drop body).thenMap (terminalMap c))⟩

theorem accepted (host : Host) (decls : VariableDeclarations scope) (tail : Derivation _ body) :
    CutSource.eliminate host (written decls tail) = some (checked host decls tail).reading :=
  (checked host decls tail).reads

private theorem exposes_pair (decls : VariableDeclarations scope) (tail : Derivation _ body)
    (point : (sumType body).family.total.At d) :
    ((Derivation.sigma (naturalForm c) tail).rebuild (drop body)).comparison.map.value.apply
      ((selectedHead decls tail).member.member.apply point) = point := by
  let old := pairVariable decls tail
  let project := ((sumType body).family.reindexFamilyMap (sumType body).family.projection).value
  let rebuilt := (Derivation.sigma (naturalForm c) tail).rebuild (drop body)
  let toOld := Comparison.factor (sumType body).family.projection
    (Map.identityMap (sumType body).family.total) rebuilt.comparison
  let value := (selectedHead decls tail).member.member.apply point
  have comparison : project.apply (toOld.map.value.apply value) = rebuilt.comparison.map.value.apply value :=
    ((sumType body).family.reindexLift (sumType body).family.projection).lift_value _ _
      (rebuilt.comparison.map.over value)
  have recover : toOld.map.value.apply value = old.member.member.apply point := by
    change toOld.map.value.apply (old.expose.member.member.apply point) = _
    rw [old.expose_member]
    exact Section.recover_value toOld (old.member.along (Map.identityMap _)) point
  have lookedUp : project.apply (old.member.member.apply point) = point := by
    change project.apply (((sumDecls decls tail).readVariable 0).member.member.apply point) = point
    rw [(sumDecls decls tail).readVariable_member]
    rfl
  exact comparison.symm.trans ((congrArg project.apply recover).trans lookedUp)

theorem number (host : Host) (decls : VariableDeclarations scope) (tail : Derivation _ body)
    (point : (sumType body).family.total.At d) :
    ((checked host decls tail).slots 0).number point = (point.2.1 : Nat) := by
  let input := (selectedHead decls tail).firstExact
  let parameter := (drop body).thenMap (terminalMap c)
  let actual : NaturalOrigin input.formation := .atom parameter
  have read := asRead_number input actual point
  have projects := congrArg
    (fun (map : Map (PresheafNat.fibrantNat.reindex parameter).family.total PresheafNat.fibrantNat.family.total) =>
      (map.apply (input.member.member.apply point)).2) (NaturalOrigin.project_atom parameter)
  let atFirst := input.member.member.apply point
  have anchor : (PresheafNat.fibrantNat.family.reindexFamilyMap (terminalMap c)).value.apply
      ((movedHead body).comparison.map.value.apply atFirst) =
        (PresheafNat.fibrantNat.family.reindexFamilyMap parameter).value.apply atFirst :=
    (PresheafNat.fibrantNat.family.reindexLift (terminalMap c)).lift_value _ _
      ((Comparison.canonical PresheafNat.fibrantNat parameter).map.over atFirst)
  refine read.trans (projects.trans ((congrArg (fun (x : PresheafNat.fibrantNat.family.total.At d) =>
    (x.2 : Nat)) anchor).symm.trans ?_))
  let pair := (selectedHead decls tail).member.member.apply point
  let unpack := ((movedHead body).value.family.sigmaNested (movedTail tail).value.family).value.apply pair
  have firstSquare :
      ((movedHead body).comparison.map.value.apply atFirst).2 =
        (((Derivation.sigma (naturalForm c) tail).rebuild (drop body)).comparison.map.value.apply pair).2.1 :=
    congrArg (fun (x : (natural c).family.total.At d) => (x.2 : Nat))
      ((movedTail tail).comparison.map.over unpack).symm
  exact firstSquare.trans (congrArg (fun (value : (sumType body).family.total.At d) => (value.2.1 : Nat))
    (exposes_pair decls tail point))

/-- The actual dependent pair substitution exposes the first member.
The argument may itself be an arbitrary checked open Nat term. -/
theorem pair_cut_exact (host : Host) (decls : VariableDeclarations scope) (tail : Derivation _ body)
    (first : Read scope) (second : Section (body.reindex first.value.member)) :
    let change := (pairTerm first.value second).member
    let cut := MixedSubstitution.Code.factor (sumScope scope body) change
    (((checked host decls tail).slots 0).pull scope cut).canonicalProof.inferredMember =
      first.canonicalProof.inferredMember := by
  intro change cut
  apply Read.same_observation
  intro d site
  rw [Read.pull_number, number]
  exact congrArg (fun (value : (natural c).family.total.At d) => (value.2 : Nat))
    (congrArg (fun (value : Map c (natural c).family.total) => value.apply site)
      (sigma_beta_first first.value second))

def cutRead (host : Host) (decls : VariableDeclarations scope) (tail : Derivation _ body)
    (first : Read scope) (second : Section (body.reindex first.value.member)) : Read scope :=
  let read := (checked host decls tail).reading
  let change := (pairTerm first.value second).member
  asRead (read.pull scope change) (pullOrigin read (checked host decls tail).isNat scope change)

theorem cutRead_exact (host : Host) (decls : VariableDeclarations scope) (tail : Derivation _ body)
    (first : Read scope) (second : Section (body.reindex first.value.member)) :
    (cutRead host decls tail first second).canonicalProof.inferredMember = first.canonicalProof.inferredMember :=
  (asRead_pull_exact _ (checked host decls tail).isNat scope
    (MixedSubstitution.Code.factor (sumScope scope body) (pairTerm first.value second).member)).trans
      (pair_cut_exact host decls tail first second)

private theorem congruent_elimination {motive : Small (natural c).family.total}
    {form : Derivation _ motive} {methods : Methods motive} (branches : Branches host decls form methods)
    (a b : Read scope) (same : a.canonicalProof.inferredMember = b.canonicalProof.inferredMember) :
    (branches.apply a).inferredMember = (branches.apply b).inferredMember := by
  have values : a.value = b.value := by
    rw [a.canonicalProof_reads, b.canonicalProof_reads] at same
    exact eq_of_heq ((InferredMember.mk.injEq ..).mp same).2.1
  obtain ⟨_, _⟩ := a
  obtain ⟨_, _⟩ := b
  cases values
  rfl

/-- Cutting the original unannotated projection by a pair with zero
first member exposes the exact zero rule of the dependent recursor. -/
theorem cut_zero_beta (tail : Derivation _ body)
    {motive : Small (natural c).family.total} {form : Derivation _ motive} {methods : Methods motive}
    (branches : Branches host decls form methods) (second : Section (body.reindex (zero (c := c)).member)) :
    (branches.apply (cutRead host decls tail (Read.zero scope) second)).inferredMember =
      (zeroReduct form branches.zeroProof).inferredMember :=
  (congruent_elimination branches _ _ (cutRead_exact host decls tail (Read.zero scope) second)).trans
    (zeroBeta_exact form methods branches.zeroProof)

/-- A successor first member exposes the exact dependent method cut.
The predecessor is an actual checked term and may still be neutral. -/
theorem cut_successor_beta (tail : Derivation _ body)
    {motive : Small (natural c).family.total} {form : Derivation _ motive} {methods : Methods motive}
    (branches : Branches host decls form methods) (predecessor : Read scope)
    (second : Section (body.reindex (successor predecessor.value).member)) :
    (branches.apply (cutRead host decls tail predecessor.successor second)).inferredMember =
      (successorReduct form methods predecessor.value branches.stepProof).inferredMember :=
  (congruent_elimination branches _ _ (cutRead_exact host decls tail predecessor.successor second)).trans
    (successorBeta_exact form methods branches.stepProof)

/-- The same projection/cut computation applies to a genuinely written
ordinary substitution. Two independently checked lexical fields build
the whole dependent pair and the very map used by the original cut. -/
theorem written_pair_cut (host : Host) (decls : VariableDeclarations scope) (tail : Derivation _ body)
    (lhs rhs : LexicalTerm n scope.dimensionCount)
    {left : SurfaceAt scope (naturalForm c)} {right : SurfaceAt scope (.pull tail left.member.member)}
    (leftAt : Lexical.Checks host.lexical scope decls lhs ⟨⟨_, naturalForm c⟩, none⟩ left)
    (rightAt : Lexical.Checks host.lexical scope decls rhs ⟨⟨_, .pull tail left.member.member⟩, none⟩ right) :
    let pair := ExpectedType.pairResult tail left right
    let ctx := SubstitutionContext.singleTerm decls (.sigma (naturalForm c) tail) (.pair lhs rhs) pair.member
    let projection := checked host decls tail
    Lexical.Checks host.lexical scope decls (.pair lhs rhs) ⟨⟨_, .sigma (naturalForm c) tail⟩, none⟩ pair ∧
      CutSource.eliminate host (.cut ctx projection.written) =
        some (projection.reading.pull scope ctx.geometry.map) ∧
      (asRead (projection.reading.pull scope ctx.geometry.map)
        (pullOrigin projection.reading projection.isNat scope ctx.geometry.map)).canonicalProof.inferredMember =
        InferredMember.mk _ left.member (naturalForm c) := by
  intro pair ctx projection
  have checkedPair := Lexical.Checks.pair
    (goal := ⟨⟨sumType body, .sigma (naturalForm c) tail⟩, none⟩) (site := .direct) rfl leftAt rightAt
  refine ⟨checkedPair, projection.cut_reads (ctx := ctx), ?_⟩
  exact (cutRead_exact host decls tail ⟨left.member, left.term.read.allowCuts⟩ right.member).trans
    (Read.canonicalProof_reads _)

end FirstNatProjection
end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Scoped
