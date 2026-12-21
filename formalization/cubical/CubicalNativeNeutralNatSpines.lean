import CubicalNativeNeutralNatSource

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Scoped

open FormationCompiler (Comparison Derivation)
open ScheduledRussellProducts (Small)

namespace WrittenNeutral

private def extend {p q : Prop} (equivalent : p ↔ q) : Decidable p → Decidable q
  | .isTrue proof => .isTrue (equivalent.mp proof)
  | .isFalse impossible => .isFalse (fun proof => impossible (equivalent.mpr proof))

/-- Recognize the original written variable and every native elimination
frame of a neutral spine. Arguments are left to the actual type checker. -/
def decide : {c : Presheaf.{0}} → {n : Nat} → {scope : Telescope c n} →
    {decls : VariableDeclarations scope} → (written : CutSource scope decls) → Decidable (WrittenNeutral written)
  | _, _, _, _, .variable index => .isTrue (.variable index)
  | _, _, _, _, .apply head arg => extend ⟨.apply arg, fun proof => by cases proof; assumption⟩ (decide head)
  | _, _, _, _, .first head => extend ⟨.first, fun proof => by cases proof; assumption⟩ (decide head)
  | _, _, _, _, .second head => extend ⟨.second, fun proof => by cases proof; assumption⟩ (decide head)
  | _, _, _, _, .pathApply head position =>
    extend ⟨.pathApply position, fun proof => by cases proof; assumption⟩ (decide head)
  | _, _, _, _, .unglue head => extend ⟨.unglue, fun proof => by cases proof; assumption⟩ (decide head)
  | _, _, _, _, .ascribe _ _ => .isFalse (fun proof => by cases proof)
  | _, _, _, _, .ascribeCode _ _ => .isFalse (fun proof => by cases proof)
  | _, _, _, _, .ascribeBuilt _ _ => .isFalse (fun proof => by cases proof)
  | _, _, _, _, .ascribeBuiltCode _ _ => .isFalse (fun proof => by cases proof)
  | _, _, _, _, .name _ => .isFalse (fun proof => by cases proof)
  | _, _, _, _, .cut _ _ => .isFalse (fun proof => by cases proof)
  | _, _, _, _, .lambda _ _ => .isFalse (fun proof => by cases proof)
  | _, _, _, _, .pair _ _ _ _ => .isFalse (fun proof => by cases proof)
  | _, _, _, _, .pathAbstract _ => .isFalse (fun proof => by cases proof)
  | _, _, _, _, .pathAt _ _ _ _ => .isFalse (fun proof => by cases proof)
  | _, _, _, _, .glue _ _ _ => .isFalse (fun proof => by cases proof)
  | _, _, _, _, .compose _ _ _ _ => .isFalse (fun proof => by cases proof)

end WrittenNeutral

namespace NaturalOrigin

/-- Supplied formation leaves are opaque. Only their primitive Nat
origins are queried; structural pulls are handled by the resolver. -/
abbrev AtomQuery :=
  ∀ {old new : Presheaf.{0}} (leaf : Small old) (change : Map new old),
    Option (NaturalOrigin (.pull (.given leaf) change))

def AtomQuery.Complete (query : AtomQuery) : Prop :=
  ∀ {old new : Presheaf.{0}} (leaf : Small old) (change : Map new old),
    Nonempty (NaturalOrigin (.pull (.given leaf) change)) → (query leaf change).isSome = true

def infer (query : AtomQuery) :
    {c : Presheaf.{0}} → {A : Small c} → (form : Derivation c A) → Option (NaturalOrigin form)
  | _, _, .pull (.given leaf) change => query leaf change
  | _, _, .pull form change => (infer query form).map (fun origin => origin.pull change)
  | _, _, .given _ | _, _, .universeTerm _ | _, _, .pi _ _ | _, _, .sigma _ _ |
      _, _, .path _ _ | _, _, .glue _ _ _ => none

private theorem infer_pull (query : AtomQuery) {old new : Presheaf.{0}} {A : Small old}
    {form : Derivation old A} (origin : NaturalOrigin form) (change : Map new old) :
    infer query (.pull form change) = (infer query form).map (fun prior => prior.pull change) := by
  cases origin <;> rfl

theorem infer_complete (query : AtomQuery) (complete : query.Complete)
    {c : Presheaf.{0}} {A : Small c} {form : Derivation c A} (origin : NaturalOrigin form) :
    (infer query form).isSome = true := by
  induction origin with
  | atom parameter => exact complete _ parameter ⟨.atom parameter⟩
  | pull prior change ih =>
    rw [infer_pull query prior change, Option.isSome_map]
    exact ih

theorem infer_iff (query : AtomQuery) (complete : query.Complete)
    {c : Presheaf.{0}} {A : Small c} (form : Derivation c A) :
    (infer query form).isSome = true ↔ Nonempty (NaturalOrigin form) := by
  constructor
  · intro found
    obtain ⟨origin, _⟩ := Option.isSome_iff_exists.mp found
    exact ⟨origin⟩
  · rintro ⟨origin⟩
    exact infer_complete query complete origin

/-- A Nat leaf survives the formation compiler's actual reassociation
of pullbacks. This carries the primitive evidence through generic
dependent head reconstruction. -/
def rebuild {old new : Presheaf.{0}} {A : Small old} {form : Derivation old A}
    (origin : NaturalOrigin form) (change : Map new old) : NaturalOrigin (form.rebuild change).tree :=
  match origin with
  | .atom parameter => .atom (change.thenMap parameter)
  | .pull prior outer => prior.rebuild (change.thenMap outer)

def canonicalPull {old new : Presheaf.{0}} (change : Map new old) :
    NaturalOrigin (.pull (naturalForm old) change) :=
  .pull (.atom (terminalMap old)) change

theorem canonicalPull_number {old new : Presheaf.{0}} (change : Map new old)
    (value : ((natural old).reindex change).family.total.At d) :
    ((canonicalPull change).project.map.value.apply value).2 = (value.2 : Nat) :=
  congrArg (fun (map : Map ((natural old).reindex change).family.total PresheafNat.fibrantNat.family.total) =>
    (map.apply value).2) ((project_pull (.atom (terminalMap old)) change).trans
      (congrArg (fun map => ((natural old).family.reindexFamilyMap change).value.thenMap map)
        (project_atom (terminalMap old))))

theorem canonicalPull_forward_number {old new : Presheaf.{0}} (change : Map new old)
    (value : ((natural old).reindex change).family.total.At d) :
    ((canonicalPull change).project.iso.forward.value.apply value).2 = (value.2 : Nat) := by
  let project := (canonicalPull change).project
  exact (congrArg (fun (item : PresheafNat.fibrantNat.family.total.At d) => (item.2 : Nat))
    (Fibrant.reindexIso_forward_project project.map project.lift project.preserves value)).trans
    (canonicalPull_number change value)

end NaturalOrigin

variable {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope} {host : Host}

namespace CheckedNeutral

abbrev Candidate (host : Host) (written : CutSource scope decls) :=
  {checked : CheckedNeutral host decls // checked.written = written}

/-- Type the original source with the actual compiler, including its
selected dependent product, sum, Path and Glue eliminators. The result
is a proof-carrying operand for the suspended Nat recursor. -/
def infer (host : Host) (query : NaturalOrigin.AtomQuery) (written : CutSource scope decls) :
    Option (Candidate host written) :=
  match WrittenNeutral.decide written with
  | .isFalse _ => none
  | .isTrue neutral =>
    match selected : CutSource.eliminate host written with
    | none => none
    | some reading =>
      (NaturalOrigin.infer query reading.formation).map (fun origin =>
        ⟨⟨written, neutral, reading, CutSource.eliminate_reflects host written reading selected, origin⟩, rfl⟩)

theorem infer_complete (query : NaturalOrigin.AtomQuery) (complete : query.Complete)
    (written : CutSource scope decls) (spine : WrittenNeutral written)
    (reading : SurfaceReading scope) (accepted : Derives host written reading)
    (origin : NaturalOrigin reading.formation) :
    ∃ output : Candidate host written, infer host query written = some output ∧ output.val.reading = reading := by
  unfold infer
  cases chosen : WrittenNeutral.decide written with
  | isFalse impossible => exact (impossible spine).elim
  | isTrue proof =>
    obtain ⟨actual, recognized⟩ := Option.isSome_iff_exists.mp (NaturalOrigin.infer_complete query complete origin)
    simp only
    split
    · rename_i selected
      rw [accepted.accepts] at selected
      contradiction
    · rename_i found selected
      have same := Option.some.inj (selected.symm.trans accepted.accepts)
      subst found
      rw [recognized]
      exact ⟨_, rfl, rfl⟩

end CheckedNeutral

namespace Branches

theorem apply_congr_observation {motive : Small (natural c).family.total} {form : Derivation _ motive}
    {methods : Methods motive} (branches : Branches host decls form methods)
    (a b : Read scope) (same : a.canonicalProof.inferredMember = b.canonicalProof.inferredMember) :
    (branches.apply a).inferredMember = (branches.apply b).inferredMember := by
  rw [a.canonicalProof_reads, b.canonicalProof_reads] at same
  have members : a.value = b.value := eq_of_heq ((InferredMember.mk.injEq ..).mp same).2.1
  obtain ⟨_, _⟩ := a
  obtain ⟨_, _⟩ := b
  cases members
  rfl

end Branches

private def atSelectedNat {base : Presheaf.{0}} (change : Map c base) (member : Read scope) :
    Section ((natural base).reindex change) :=
  DependentPiSigma.convert (CutFreeJudgement.reverseIso (NaturalOrigin.canonicalPull change).project.iso) member.value

private theorem atSelectedNat_number {base : Presheaf.{0}} (change : Map c base)
    (member : Read scope) (site : c.At d) :
    ((atSelectedNat change member).member.apply site).2 = member.number site :=
  (NaturalOrigin.canonicalPull_forward_number change ((atSelectedNat change member).member.apply site)).symm.trans
    (congrArg (fun (value : (natural c).family.total.At d) => (value.2 : Nat))
      ((NaturalOrigin.canonicalPull change).project.iso.forward_backward (member.value.member.apply site)))

private abbrev lastDrop (type : Small c) : Map type.family.total c :=
  (Map.identityMap type.family.total).thenMap type.family.projection

private theorem read_last_rebuilt {type : Small c} (decls : VariableDeclarations scope)
    (form : Derivation c type) (point : type.family.total.At d) :
    (form.rebuild (lastDrop type)).comparison.map.value.apply
      ((((decls.termExtension form).readVariable 0).expose.member).member.apply point) = point := by
  let old := (decls.termExtension form).readVariable 0
  let project := (type.family.reindexFamilyMap type.family.projection).value
  let rebuilt := form.rebuild (lastDrop type)
  let toOld := Comparison.factor type.family.projection (Map.identityMap type.family.total) rebuilt.comparison
  let value := old.expose.member.member.apply point
  have comparison : project.apply (toOld.map.value.apply value) = rebuilt.comparison.map.value.apply value :=
    (type.family.reindexLift type.family.projection).lift_value _ _ (rebuilt.comparison.map.over value)
  have recover : toOld.map.value.apply value = old.member.member.apply point := by
    change toOld.map.value.apply (old.expose.member.member.apply point) = _
    rw [old.expose_member]
    exact Section.recover_value toOld (old.member.along (Map.identityMap _)) point
  have lookup : project.apply (old.member.member.apply point) = point := by
    change project.apply (((decls.termExtension form).readVariable 0).member.member.apply point) = point
    rw [(decls.termExtension form).readVariable_member]
    rfl
  exact comparison.symm.trans ((congrArg project.apply recover).trans lookup)

namespace SecondNatProjection

variable {domain : Small c}

abbrev sumType (domain : Small c) := domain.sigma (natural domain.family.total)

abbrev sumScope (scope : Telescope c n) (domain : Small c) := scope.term (sumType domain)

private abbrev sumForm (head : Derivation c domain) := Derivation.sigma head (naturalForm domain.family.total)

abbrev sumDecls (decls : VariableDeclarations scope) (head : Derivation c domain) :=
  decls.termExtension (sumForm head)

def written (decls : VariableDeclarations scope) (head : Derivation c domain) :
    CutSource (sumScope scope domain) (sumDecls decls head) :=
  .second (.variable 0)

private abbrev movedHead (head : Derivation c domain) := head.rebuild (lastDrop (sumType domain))

private abbrev movedTail (head : Derivation c domain) :=
  (naturalForm domain.family.total).rebuild (movedHead head).comparison.map.value

private def selected (decls : VariableDeclarations scope) (head : Derivation c domain) :
    SurfaceReading.SumHead (sumScope scope domain) :=
  let exposed := ((sumDecls decls head).readVariable 0).expose
  ⟨(movedHead head).value, (movedTail head).value, (movedHead head).tree, (movedTail head).tree,
    exposed.member, exposed.term, rfl⟩

private def resultOrigin (decls : VariableDeclarations scope) (head : Derivation c domain) :
    NaturalOrigin (selected decls head).secondExact.formation :=
  .pull (.atom ((movedHead head).comparison.map.value.thenMap (terminalMap domain.family.total)))
    (sigmaFirst (selected decls head).member).member

/-- No ascription or lookup is required for the original written second
projection. Its Nat fibre is selected by the actual first projection. -/
def checked (host : Host) (decls : VariableDeclarations scope) (head : Derivation c domain) :
    CheckedNeutral host (sumDecls decls head) :=
  ⟨written decls head, .second (.variable 0), (selected decls head).secondExact,
    .second (.variable (sumDecls decls head) 0) rfl, resultOrigin decls head⟩

theorem accepted (host : Host) (decls : VariableDeclarations scope) (head : Derivation c domain) :
    CutSource.eliminate host (written decls head) = some (checked host decls head).reading :=
  (checked host decls head).reads

/-- Reading the actual inferred second section, then identifying its
selected pullback with Nat, reads the literal second coordinate. -/
theorem number (host : Host) (decls : VariableDeclarations scope) (head : Derivation c domain)
    (point : (sumType domain).family.total.At d) :
    ((checked host decls head).slots 0).number point = (point.2.2 : Nat) := by
  let pair := selected decls head
  let input := pair.secondExact
  let atFirst := (sigmaFirst pair.member).member
  let parameter := (movedHead head).comparison.map.value.thenMap (terminalMap domain.family.total)
  let tail := (movedTail head).value
  let atom := NaturalOrigin.atom parameter
  let origin := resultOrigin decls head
  let value := input.member.member.apply point
  have outside : (origin.project.map.value.apply value).2 =
      ((PresheafNat.fibrantNat.family.reindexFamilyMap parameter).value.apply
        ((tail.family.reindexFamilyMap atFirst).value.apply value)).2 :=
    congrArg (fun (map : Map (tail.reindex atFirst).family.total PresheafNat.fibrantNat.family.total) =>
      (map.apply value).2) ((NaturalOrigin.project_pull atom atFirst).trans
        (congrArg (fun next => (tail.family.reindexFamilyMap atFirst).value.thenMap next)
          (NaturalOrigin.project_atom parameter)))
  let unpack := pair.domain.family.sigmaNested pair.codomain.family
  have projected : (tail.family.reindexFamilyMap atFirst).value.apply value =
      unpack.value.apply (pair.member.member.apply point) :=
    Section.recover_value (Comparison.canonical tail atFirst)
      ⟨pair.member.member.thenMap unpack.value, fun _ => rfl⟩ point
  let unpacked := unpack.value.apply (pair.member.member.apply point)
  have anchor : (PresheafNat.fibrantNat.family.reindexFamilyMap (terminalMap domain.family.total)).value.apply
      ((movedTail head).comparison.map.value.apply unpacked) =
        (PresheafNat.fibrantNat.family.reindexFamilyMap parameter).value.apply unpacked :=
    (PresheafNat.fibrantNat.family.reindexLift (terminalMap domain.family.total)).lift_value _ _
      ((Comparison.canonical PresheafNat.fibrantNat parameter).map.over unpacked)
  refine (asRead_number input origin point).trans (outside.trans ?_)
  have secondSquare : ((movedTail head).comparison.map.value.apply unpacked).2 =
      (((sumForm head).rebuild (lastDrop (sumType domain))).comparison.map.value.apply
        (pair.member.member.apply point)).2.2 := rfl
  have pairRead := congrArg (fun (item : (sumType domain).family.total.At d) => (item.2.2 : Nat))
    (read_last_rebuilt decls (sumForm head) point)
  exact (congrArg (fun item => ((PresheafNat.fibrantNat.family.reindexFamilyMap parameter).value.apply item).2)
      projected).trans ((congrArg (fun (x : PresheafNat.fibrantNat.family.total.At d) => (x.2 : Nat)) anchor).symm.trans
    (secondSquare.trans pairRead))

/-- Substitute a genuine typed dependent pair. Its second member is
transported to the fibre chosen by the actual supplied first member. -/
def cutRead (host : Host) (decls : VariableDeclarations scope) (head : Derivation c domain)
    (first : Section domain) (second : Read scope) : Read scope :=
  let source := checked host decls head
  let change := (pairTerm first (atSelectedNat first.member second)).member
  asRead (source.reading.pull scope change) (pullOrigin source.reading source.isNat scope change)

theorem cutRead_exact (host : Host) (decls : VariableDeclarations scope) (head : Derivation c domain)
    (first : Section domain) (second : Read scope) :
    (cutRead host decls head first second).canonicalProof.inferredMember = second.canonicalProof.inferredMember := by
  let source := checked host decls head
  let member := atSelectedNat first.member second
  let change := (pairTerm first member).member
  let cut := MixedSubstitution.Code.factor (sumScope scope domain) change
  refine (asRead_pull_exact source.reading source.isNat scope cut).trans ?_
  apply Read.same_observation
  intro d site
  refine (Read.pull_number scope cut (source.slots 0) site).trans
    ((number host decls head (change.apply site)).trans ?_)
  exact atSelectedNat_number first.member second site

theorem cut_zero_beta (head : Derivation c domain) (first : Section domain)
    {motive : Small (natural c).family.total} {form : Derivation _ motive} {methods : Methods motive}
    (branches : Branches host decls form methods) :
    (branches.apply (cutRead host decls head first (Read.zero scope))).inferredMember =
      (zeroReduct form branches.zeroProof).inferredMember :=
  (branches.apply_congr_observation _ _ (cutRead_exact host decls head first (Read.zero scope))).trans
    (zeroBeta_exact form methods branches.zeroProof)

theorem cut_successor_beta (head : Derivation c domain) (first : Section domain) (predecessor : Read scope)
    {motive : Small (natural c).family.total} {form : Derivation _ motive} {methods : Methods motive}
    (branches : Branches host decls form methods) :
    (branches.apply (cutRead host decls head first predecessor.successor)).inferredMember =
      (successorReduct form methods predecessor.value branches.stepProof).inferredMember :=
  (branches.apply_congr_observation _ _ (cutRead_exact host decls head first predecessor.successor)).trans
    (successorBeta_exact form methods branches.stepProof)

end SecondNatProjection

namespace NaturalProductApplication

variable {domain : Small c}

abbrev productType (domain : Small c) := domain.pi (natural domain.family.total)

abbrev productScope (scope : Telescope c n) (domain : Small c) := scope.term (productType domain)

private abbrev productForm (head : Derivation c domain) := Derivation.pi head (naturalForm domain.family.total)

abbrev productDecls (decls : VariableDeclarations scope) (head : Derivation c domain) :=
  decls.termExtension (productForm head)

private abbrev movedHead (head : Derivation c domain) := head.rebuild (lastDrop (productType domain))

private abbrev movedTail (head : Derivation c domain) :=
  (naturalForm domain.family.total).rebuild (movedHead head).comparison.map.value

def selected (decls : VariableDeclarations scope) (head : Derivation c domain) :
    SurfaceReading.ProductHead (productScope scope domain) :=
  let exposed := ((productDecls decls head).readVariable 0).expose
  ⟨(movedHead head).value, (movedTail head).value, (movedHead head).tree, (movedTail head).tree,
    exposed.member, exposed.term, rfl⟩

abbrev Argument (decls : VariableDeclarations scope) (head : Derivation c domain) :=
  SurfaceAt (productScope scope domain) (selected decls head).head

private def resultOrigin (decls : VariableDeclarations scope) (head : Derivation c domain)
    (operand : Argument decls head) :
    NaturalOrigin ((selected decls head).applyExact operand.term).formation :=
  .pull (.atom ((movedHead head).comparison.map.value.thenMap (terminalMap domain.family.total))) operand.member.member

/-- The literal application of the newest variable selects its rebuilt
product head and the Nat family at the actual checked argument. The
domain coercion is the original application's own registry premise. -/
def checked (host : Host) (decls : VariableDeclarations scope) (head : Derivation c domain)
    {arg : CutSource (productScope scope domain) (productDecls decls head)} {reading : SurfaceReading _}
    (argAt : Derives host arg reading) (operand : Argument decls head)
    (coerced : reading.coerce host.lexical.conversions (selected decls head).head = some operand) :
    CheckedNeutral host (productDecls decls head) :=
  ⟨.apply (.variable 0) arg, .apply arg (.variable 0), (selected decls head).applyExact operand.term,
    .apply (.variable (productDecls decls head) 0) rfl argAt coerced, resultOrigin decls head operand⟩

private def argumentAt (decls : VariableDeclarations scope) (head : Derivation c domain)
    (operand : Argument decls head) (point : (productType domain).family.total.At d) : domain.family.total.At d :=
  (movedHead head).comparison.map.value.apply (operand.member.member.apply point)

private theorem argument_over (decls : VariableDeclarations scope) (head : Derivation c domain)
    (operand : Argument decls head) (point : (productType domain).family.total.At d) :
    domain.family.projection.apply (argumentAt decls head operand point) = point.1 :=
  ((movedHead head).comparison.map.over (operand.member.member.apply point)).trans
    (congrArg (lastDrop (productType domain)).apply (operand.member.indexed point))

theorem number (decls : VariableDeclarations scope) (head : Derivation c domain)
    (operand : Argument decls head) (point : (productType domain).family.total.At d) :
    (asRead ((selected decls head).applyExact operand.term) (resultOrigin decls head operand)).number point =
      (DependentProduct.evaluate point (argumentAt decls head operand point)
        (argument_over decls head operand point)).2 := by
  let fn := selected decls head
  let input := fn.applyExact operand.term
  let localArg := operand.member.member
  let type := (movedTail head).value
  let parameter := (movedHead head).comparison.map.value.thenMap (terminalMap domain.family.total)
  let atom := NaturalOrigin.atom parameter
  let origin := resultOrigin decls head operand
  let value := input.member.member.apply point
  have projects : (origin.project.map.value.apply value).2 =
      ((PresheafNat.fibrantNat.family.reindexFamilyMap parameter).value.apply
        ((type.family.reindexFamilyMap localArg).value.apply value)).2 :=
    congrArg (fun (map : Map (type.reindex localArg).family.total PresheafNat.fibrantNat.family.total) =>
      (map.apply value).2) ((NaturalOrigin.project_pull atom localArg).trans
        (congrArg (fun next => (type.family.reindexFamilyMap localArg).value.thenMap next)
          (NaturalOrigin.project_atom parameter)))
  let fnHere := fn.member.member.apply point
  let argHere := localArg.apply point
  let live := (openBody fn.member).member.apply argHere
  have recover : (type.family.reindexFamilyMap localArg).value.apply value = live :=
    Section.recover_value (Comparison.canonical type localArg) ((openBody fn.member).along localArg) point
  have anchor : (PresheafNat.fibrantNat.family.reindexFamilyMap (terminalMap domain.family.total)).value.apply
      ((movedTail head).comparison.map.value.apply live) =
        (PresheafNat.fibrantNat.family.reindexFamilyMap parameter).value.apply live :=
    (PresheafNat.fibrantNat.family.reindexLift (terminalMap domain.family.total)).lift_value _ _
      ((Comparison.canonical PresheafNat.fibrantNat parameter).map.over live)
  have fits : fn.domain.family.projection.apply argHere = fnHere.1 :=
    (operand.member.indexed point).trans (fn.member.indexed point).symm
  have evaluates : live = DependentProduct.evaluate fnHere argHere fits :=
    DependentProduct.evaluate_eq (congrArg fn.member.member.apply (operand.member.indexed point)) rfl
      (fn.member.indexed (fn.domain.family.projection.apply argHere)).symm fits
  let mapped := ((productForm head).rebuild (lastDrop (productType domain))).comparison.map.value.apply fnHere
  have oldFits : domain.family.projection.apply (argumentAt decls head operand point) = mapped.1 :=
    ((movedHead head).comparison.map.over argHere).trans (congrArg (lastDrop (productType domain)).apply fits)
  have evaluatesMapped :
      (movedTail head).comparison.map.value.apply (DependentProduct.evaluate fnHere argHere fits) =
        DependentProduct.evaluate mapped (argumentAt decls head operand point) oldFits :=
    DependentProduct.productMap_evaluate (movedHead head).comparison.map (movedTail head).comparison.map
      (movedHead head).comparison.lift fnHere argHere fits oldFits
  have mappedNumber : (DependentProduct.evaluate mapped (argumentAt decls head operand point) oldFits).2 =
      (DependentProduct.evaluate point (argumentAt decls head operand point)
        (argument_over decls head operand point)).2 :=
    congrArg (fun (item : (natural domain.family.total).family.total.At d) => (item.2 : Nat))
      (DependentProduct.evaluate_eq (read_last_rebuilt decls (productForm head) point) rfl oldFits
        (argument_over decls head operand point))
  exact (asRead_number input origin point).trans (projects.trans
    ((congrArg (fun item => ((PresheafNat.fibrantNat.family.reindexFamilyMap parameter).value.apply item).2)
      recover).trans ((congrArg (fun (item : PresheafNat.fibrantNat.family.total.At d) => (item.2 : Nat))
        anchor).symm.trans ((congrArg (fun item => ((movedTail head).comparison.map.value.apply item).2)
          evaluates).trans ((congrArg (fun (item : (natural domain.family.total).family.total.At d) =>
            (item.2 : Nat)) evaluatesMapped).trans mappedNumber)))))

def constantBody (domain : Small c) (member : Read scope) : Read (.term scope domain) :=
  member.pull (.term scope domain) (MixedSubstitution.Code.factor scope domain.family.projection)

def constantFunction (domain : Small c) (member : Read scope) : Section (productType domain) :=
  DependentPiSigma.lambda (constantBody domain member).value

def constantFunctionProof (head : Derivation c domain) (member : Read scope) :
    NativeJudgement true scope (constantFunction domain member) :=
  .lambda head (constantBody domain member).proof

def lambdaCutRead (decls : VariableDeclarations scope) (head : Derivation c domain) (operand : Argument decls head)
    (body : Section (natural domain.family.total)) : Read scope :=
  let input := (selected decls head).applyExact operand.term
  let change := (DependentPiSigma.lambda body).member
  asRead (input.pull scope change) (pullOrigin input (resultOrigin decls head operand) scope change)

/-- The lambda substituted into the function position may affect the
original argument expression. This computes the actual argument over
that very substitution, before substituting it into the body. -/
def lambdaArgument (decls : VariableDeclarations scope) (head : Derivation c domain) (operand : Argument decls head)
    (body : Section (natural domain.family.total)) : Section domain :=
  let change := (DependentPiSigma.lambda body).member
  ⟨(change.thenMap operand.member.member).thenMap (movedHead head).comparison.map.value,
    fun site => argument_over decls head operand (change.apply site)⟩

def lambdaReduct (decls : VariableDeclarations scope) (head : Derivation c domain) (operand : Argument decls head)
    {body : Section (natural domain.family.total)}
    (bodyProof : NativeJudgement true (.term scope domain) body) : Read scope :=
  let change := (lambdaArgument decls head operand body).member
  let iso := (NaturalOrigin.canonicalPull change).project.iso
  ⟨DependentPiSigma.convert iso (body.pull change),
    .convert (naturalForm c) iso (.substitute rfl (MixedSubstitution.Code.factor (.term scope domain) change) bodyProof)⟩

/-- The independent native body cut gives the complete inferred read
of the old neutral application after substitution of a lambda. -/
theorem lambda_cut_exact (decls : VariableDeclarations scope) (head : Derivation c domain) (operand : Argument decls head)
    {body : Section (natural domain.family.total)}
    (bodyProof : NativeJudgement true (.term scope domain) body) :
    (lambdaCutRead decls head operand body).canonicalProof.inferredMember =
      (lambdaReduct decls head operand bodyProof).canonicalProof.inferredMember := by
  let input := (selected decls head).applyExact operand.term
  let origin := resultOrigin decls head operand
  let change := (DependentPiSigma.lambda body).member
  let cut := MixedSubstitution.Code.factor (productScope scope domain) change
  refine (asRead_pull_exact input origin scope cut).trans ?_
  apply Read.same_observation
  intro d site
  let select := (lambdaArgument decls head operand body).member
  have computes :
      (DependentProduct.evaluate (change.apply site) (argumentAt decls head operand (change.apply site))
        (argument_over decls head operand (change.apply site))).2 = (body.member.apply (select.apply site)).2 := rfl
  have projected : ((body.pull select).member.apply site).2 = (body.member.apply (select.apply site)).2 := rfl
  have readBody : (lambdaReduct decls head operand bodyProof).number site = (body.member.apply (select.apply site)).2 :=
    (NaturalOrigin.canonicalPull_forward_number select ((body.pull select).member.apply site)).trans projected
  exact (Read.pull_number scope cut (asRead input origin) site).trans
    ((number decls head operand (change.apply site)).trans (computes.trans readBody.symm))

/-- Cut the actual unannotated application by a lambda whose body is
the already checked Nat operand, weakened to the function binder. -/
def cutRead (decls : VariableDeclarations scope) (head : Derivation c domain) (operand : Argument decls head)
    (member : Read scope) : Read scope :=
  let input := (selected decls head).applyExact operand.term
  let change := (constantFunction domain member).member
  asRead (input.pull scope change) (pullOrigin input (resultOrigin decls head operand) scope change)

theorem cutRead_exact (decls : VariableDeclarations scope) (head : Derivation c domain) (operand : Argument decls head)
    (member : Read scope) :
    (cutRead decls head operand member).canonicalProof.inferredMember = member.canonicalProof.inferredMember := by
  let input := (selected decls head).applyExact operand.term
  let origin := resultOrigin decls head operand
  let change := (constantFunction domain member).member
  let cut := MixedSubstitution.Code.factor (productScope scope domain) change
  refine (asRead_pull_exact input origin scope cut).trans ?_
  apply Read.same_observation
  intro d site
  let argument := argumentAt decls head operand (change.apply site)
  have computes : (DependentProduct.evaluate (change.apply site) argument
      (argument_over decls head operand (change.apply site))).2 = (constantBody domain member).number argument :=
    rfl
  have weaken : (constantBody domain member).number argument =
      member.number (domain.family.projection.apply argument) :=
    Read.pull_number _ _ member argument
  have over : member.number (domain.family.projection.apply argument) = member.number site :=
    congrArg (fun parameter : c.At d => member.number parameter)
      (argument_over decls head operand (change.apply site))
  exact (Read.pull_number scope cut (asRead input origin) site).trans
    ((number decls head operand (change.apply site)).trans (computes.trans (weaken.trans over)))

theorem cut_zero_beta (head : Derivation c domain) (operand : Argument decls head)
    {motive : Small (natural c).family.total} {form : Derivation _ motive} {methods : Methods motive}
    (branches : Branches host decls form methods) :
    (branches.apply (cutRead decls head operand (Read.zero scope))).inferredMember =
      (zeroReduct form branches.zeroProof).inferredMember :=
  (branches.apply_congr_observation _ _ (cutRead_exact decls head operand (Read.zero scope))).trans
    (zeroBeta_exact form methods branches.zeroProof)

theorem cut_successor_beta (head : Derivation c domain) (operand : Argument decls head) (predecessor : Read scope)
    {motive : Small (natural c).family.total} {form : Derivation _ motive} {methods : Methods motive}
    (branches : Branches host decls form methods) :
    (branches.apply (cutRead decls head operand predecessor.successor)).inferredMember =
      (successorReduct form methods predecessor.value branches.stepProof).inferredMember :=
  (branches.apply_congr_observation _ _ (cutRead_exact decls head operand predecessor.successor)).trans
    (successorBeta_exact form methods branches.stepProof)

end NaturalProductApplication
end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Scoped
