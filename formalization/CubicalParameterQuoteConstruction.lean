import CubicalParameterReadback

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.NativeJudgement

open ScheduledRussellProducts (Small)
open FormationCompiler (Comparison Derivation)

/-- The only executable boundary tests needed for a particular native
tree. Data at a node use the actual dependent scopes of its premises. -/
def ParameterBoundaryData :
    {context : Presheaf.{0}} → {count : Nat} → {scope : Telescope context count} →
    {type : Small context} → {member : Section type} → NativeJudgement cuts scope member → Type
  | _, _, _, _, _, .supplied .. | _, _, _, _, _, .variable .. => Unit
  | _, _, _, _, _, .lambda _ child => ParameterBoundaryData child
  | _, _, _, _, _, .apply _ fn arg => ParameterBoundaryData fn × ParameterBoundaryData arg
  | _, _, _, _, _, .pair _ left right => ParameterBoundaryData left × ParameterBoundaryData right
  | _, _, _, _, _, .first _ child | _, _, _, _, _, .second _ child => ParameterBoundaryData child
  | _, _, _, _, _, .substitute _ _ child | _, _, _, _, _, .convert _ _ child => ParameterBoundaryData child
  | _, _, _, _, _, .path child => ParameterBoundaryData child
  | _, _, _, _, _, .pathAt (ambient := ambient) ends body _ =>
    (∀ side, ParameterBoundaryData (ends side)) × ParameterBoundaryData body × DependentPaths.BoundaryCheck ambient
  | _, _, _, _, _, .pathApply _ _ child _ => ParameterBoundaryData child
  | _, _, _, _, _, .kan (ambient := ambient) faces _ cap walls _ =>
    ParameterBoundaryData cap × (∀ i, ParameterBoundaryData (walls i)) × DependentKan.BoundaryCheck faces ambient
  | _, _, _, _, _, .glue formed base part _ =>
    ParameterBoundaryData base × ParameterBoundaryData part × DependentGlue.BoundaryCheck formed.input
  | _, _, _, _, _, .unglue _ child => ParameterBoundaryData child
  | _, _, _, _, _, .russell _ code value => ParameterBoundaryData code × ParameterBoundaryData value

/-- An explicit native conversion is readable only when the registry
selects that particular isomorphism at its original pair of formations. -/
def ExplicitQueries (registry : Conversions) :
    {context : Presheaf.{0}} → {count : Nat} → {scope : Telescope context count} →
    {type : Small context} → {member : Section type} → NativeJudgement cuts scope member → Prop
  | _, _, _, _, _, .supplied .. | _, _, _, _, _, .variable .. => True
  | _, _, _, _, _, .lambda _ child => ExplicitQueries registry child
  | _, _, _, _, _, .apply _ fn arg => ExplicitQueries registry fn ∧ ExplicitQueries registry arg
  | _, _, _, _, _, .pair _ left right => ExplicitQueries registry left ∧ ExplicitQueries registry right
  | _, _, _, _, _, .first _ child | _, _, _, _, _, .second _ child => ExplicitQueries registry child
  | _, _, _, _, _, .substitute _ _ child => ExplicitQueries registry child
  | _, _, _, _, _, .convert form iso child =>
    ExplicitQueries registry child ∧ registry.query child.formation form = some iso
  | _, _, _, _, _, .path child => ExplicitQueries registry child
  | _, _, _, _, _, .pathAt ends body _ => (∀ side, ExplicitQueries registry (ends side)) ∧ ExplicitQueries registry body
  | _, _, _, _, _, .pathApply _ _ child _ => ExplicitQueries registry child
  | _, _, _, _, _, .kan _ _ cap walls _ => ExplicitQueries registry cap ∧ ∀ i, ExplicitQueries registry (walls i)
  | _, _, _, _, _, .glue _ base part _ => ExplicitQueries registry base ∧ ExplicitQueries registry part
  | _, _, _, _, _, .unglue _ child => ExplicitQueries registry child
  | _, _, _, _, _, .russell _ code value => ExplicitQueries registry code ∧ ExplicitQueries registry value

theorem explicitQueries_cast {context : Presheaf.{0}} {scope : Telescope context count} {type : Small context}
    {first next : Section type} {registry : Conversions}
    (proof : NativeJudgement cuts scope first) (same : first = next) :
    ExplicitQueries registry (same ▸ proof : NativeJudgement cuts scope next) ↔ ExplicitQueries registry proof := by
  subst next
  rfl

/-- The reindexing step used by native elimination adds an exact query
for the comparison supplied by the freshly built native formation. -/
theorem explicitQueries_finish {old new : Presheaf.{0}} {scope : Telescope new count}
    {source : Small old} {localType : Small new} {change : Map new old} {registry : Conversions}
    (comparison : Comparison localType source change) {original : Section source} {current : Section localType}
    (form : Derivation old source) (built : NativeJudgement false scope current)
    (agrees : Section.Compares comparison original current) :
    ExplicitQueries registry (finish comparison form built agrees) ↔
      ExplicitQueries registry built ∧ registry.query built.formation (.pull form change) = some comparison.iso :=
  explicitQueries_cast _ _

/-- Identity selections for the definite annotations used by
`ParameterQuotePlan.construct`. A projection uses the stored formation
on its indicated component and a supplied formation on the other one. -/
def DefaultIdentityQueries (registry : Conversions) :
    {context : Presheaf.{0}} → {count : Nat} → {scope : Telescope context count} →
    {type : Small context} → {member : Section type} → NativeJudgement cuts scope member → Prop
  | _, _, _, _, _, .supplied .. | _, _, _, _, _, .variable .. => True
  | _, _, _, _, _, .lambda _ child => DefaultIdentityQueries registry child
  | _, _, _, _, _, .apply tail fn arg =>
    DefaultIdentityQueries registry fn ∧ DefaultIdentityQueries registry arg ∧
      IdentityQuery registry fn.formation (.pi arg.formation tail) ∧
      IdentityQuery registry arg.formation arg.formation
  | _, _, _, _, _, .pair (first := value) tail left right =>
    DefaultIdentityQueries registry left ∧ DefaultIdentityQueries registry right ∧
      IdentityQuery registry left.formation left.formation ∧
      IdentityQuery registry right.formation (.pull tail value.member)
  | _, _, _, _, _, .first (bodyType := tail) head child =>
    DefaultIdentityQueries registry child ∧ IdentityQuery registry child.formation (.sigma head (.given tail))
  | _, _, _, _, _, .second (domain := head) tail child =>
    DefaultIdentityQueries registry child ∧ IdentityQuery registry child.formation (.sigma (.given head) tail)
  | _, _, _, _, _, .substitute _ _ child | _, _, _, _, _, .convert _ _ child => DefaultIdentityQueries registry child
  | _, _, _, _, _, .path child => DefaultIdentityQueries registry child
  | context, _, _, _, _, .pathAt ends body _ =>
    (∀ side, DefaultIdentityQueries registry (ends side)) ∧ DefaultIdentityQueries registry body ∧
      (∀ side, IdentityQuery registry (ends side).formation
        (.pull body.formation (DependentPaths.endpointSite context side))) ∧
      IdentityQuery registry body.formation body.formation
  | _, _, _, _, _, .pathApply form line child _ =>
    DefaultIdentityQueries registry child ∧ IdentityQuery registry child.formation (.path form line)
  | context, _, _, _, _, .kan faces form cap walls _ =>
    DefaultIdentityQueries registry cap ∧ (∀ i, DefaultIdentityQueries registry (walls i)) ∧
      IdentityQuery registry cap.formation (.pull form (DependentPaths.endpointSite context false)) ∧
      (∀ i, IdentityQuery registry (walls i).formation (.pull form (faces i).includeInterval))
  | _, _, _, _, _, .glue formed base part _ =>
    DefaultIdentityQueries registry base ∧ DefaultIdentityQueries registry part ∧
      IdentityQuery registry base.formation formed.base ∧ IdentityQuery registry part.formation formed.part
  | _, _, _, _, _, .unglue formed child =>
    DefaultIdentityQueries registry child ∧ IdentityQuery registry child.formation formed.tree
  | _, _, _, _, _, .russell (code := member) meaning code value =>
    DefaultIdentityQueries registry code ∧ DefaultIdentityQueries registry value ∧
      IdentityQuery registry code.formation code.formation ∧
      IdentityQuery registry value.formation (DependentRussell.selectedFormation member meaning)

namespace ParameterQuotePlan

/-- Assemble the plan from the native tree itself, using the host only
for boundary comparisons and the registry's actual selections. -/
def construct {registry : Conversions} :
    {context : Presheaf.{0}} → {count : Nat} → {scope : Telescope context count} →
    {type : Small context} → {member : Section type} → (proof : NativeJudgement false scope member) →
    ParameterBoundaryData proof → DefaultIdentityQueries registry proof → ExplicitQueries registry proof →
    ParameterQuotePlan registry proof
  | _, _, _, _, _, .supplied form member, _, _, _ => .supplied form member
  | _, _, _, _, _, .variable scope index, _, _, _ => .variable scope index
  | _, _, _, _, _, .lambda form child, tests, ids, exact => .lambda form (construct child tests ids exact)
  | _, _, _, _, _, .apply tail fn arg, tests, ids, exact =>
    .apply tail (construct fn tests.1 ids.1 exact.1) (construct arg tests.2 ids.2.1 exact.2) ids.2.2.1 ids.2.2.2
  | _, _, _, _, _, .pair tail left right, tests, ids, exact =>
    .pair tail (construct left tests.1 ids.1 exact.1) (construct right tests.2 ids.2.1 exact.2) ids.2.2.1 ids.2.2.2
  | _, _, _, _, _, .first (bodyType := tail) head child, tests, ids, exact =>
    .first head (.given tail) (construct child tests ids.1 exact) ids.2
  | _, _, _, _, _, .second (domain := head) tail child, tests, ids, exact =>
    .second (.given head) tail (construct child tests ids.1 exact) ids.2
  | _, _, _, _, _, .substitute impossible _ _, _, _, _ => nomatch impossible
  | _, _, _, _, _, .convert form iso child, tests, ids, exact =>
    .convert form iso (construct child tests ids exact.1) exact.2
  | _, _, _, _, _, .path child, tests, ids, exact => .path (construct child tests ids exact)
  | _, _, _, _, _, .pathAt ends body fits, tests, ids, exact =>
    .pathAt fits tests.2.2 (fun side => construct (ends side) (tests.1 side) (ids.1 side) (exact.1 side))
      (construct body tests.2.1 ids.2.1 exact.2) ids.2.2.1 ids.2.2.2
  | _, _, _, _, _, .pathApply form line child _, tests, ids, exact =>
    .pathApply form line (construct child tests ids.1 exact) ids.2
  | _, _, _, _, _, .kan faces form cap walls fits, tests, ids, exact =>
    .kan faces form tests.2.2 fits (construct cap tests.1 ids.1 exact.1)
      (fun i => construct (walls i) (tests.2.1 i) (ids.2.1 i) (exact.2 i)) ids.2.2.1 ids.2.2.2
  | _, _, _, _, _, .glue formed base part fits, tests, ids, exact =>
    .glue formed fits tests.2.2 (construct base tests.1 ids.1 exact.1)
      (construct part tests.2.1 ids.2.1 exact.2) ids.2.2.1 ids.2.2.2
  | _, _, _, _, _, .unglue formed child, tests, ids, exact =>
    .unglue formed (construct child tests ids.1 exact) ids.2
  | _, _, _, _, _, .russell meaning code value, tests, ids, exact =>
    .russell meaning (construct code tests.1 ids.1 exact.1)
      (construct value tests.2 ids.2.1 exact.2) ids.2.2.1 ids.2.2.2

theorem explicitQueries {context : Presheaf.{0}} {scope : Telescope context count} {type : Small context}
    {member : Section type} {registry : Conversions} {proof : NativeJudgement false scope member}
    (plan : ParameterQuotePlan registry proof) : ExplicitQueries registry proof := by
  induction plan <;> simp_all only [ExplicitQueries, and_true, implies_true]

theorem exists_iff_explicitQueries {context : Presheaf.{0}} {scope : Telescope context count} {type : Small context}
    {member : Section type} {registry : Conversions} (proof : NativeJudgement false scope member)
    (tests : ParameterBoundaryData proof) (ids : DefaultIdentityQueries registry proof) :
    Nonempty (ParameterQuotePlan registry proof) ↔ ExplicitQueries registry proof :=
  ⟨fun ⟨plan⟩ => plan.explicitQueries, fun exact => ⟨construct proof tests ids exact⟩⟩

end ParameterQuotePlan

/-- Availability of exact host tests and the actual queries of the
fixed annotation policy. It contains no raw term or quotation plan. -/
def ParameterQuotationReady {context : Presheaf.{0}} {scope : Telescope context count} {type : Small context}
    {member : Section type} (registry : Conversions) (proof : NativeJudgement false scope member) : Prop :=
  Nonempty (ParameterBoundaryData proof) ∧ DefaultIdentityQueries registry proof ∧ ExplicitQueries registry proof

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.NativeJudgement

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.ParameterRaw

open FormationCompiler (Derivation)
open NativeJudgement (ParameterQuotationReady ParameterQuotePlan)

/-- Eliminate the actual native reading and reconstruct its parameter
quotation from its host tests and registry evidence. -/
theorem infer_quoteCutFree {context : Presheaf.{0}} {scope : Telescope context count}
    {registry : Conversions} {term : ParameterRaw scope} {typed : Typed scope} (accepted : term.infer registry = some typed)
    (ready : ∀ output : NativeJudgement false scope typed.checked.member,
      output.formation = typed.checked.derivation.formation → output.tree = term.ruleTree →
        ParameterQuotationReady registry output) :
    ∃ target : ParameterRaw scope, ∃ rebuilt : Typed scope,
      target.CutFreeSyntax ∧ target.infer registry = some rebuilt ∧
        rebuilt.inferredMember = typed.inferredMember ∧ target.ruleTree = term.ruleTree := by
  obtain ⟨output, formation, tree⟩ := infer_cutFree accepted
  obtain ⟨⟨tests⟩, identity, explicit⟩ := ready output formation tree
  let quoted := (ParameterQuotePlan.construct output tests identity explicit).emit
  exact ⟨quoted.term, quoted.typed, quoted.cutFree, quoted.recheck,
    quoted.reading.trans (congrArg (InferredMember.mk typed.type typed.checked.member) formation),
    quoted.tree.trans tree⟩

/-- The same reconstruction after a mixed cut. The inferred formation
is its literal pull, and the source rule tree is retained. -/
theorem infer_quoteCutFreeAlong {context new : Presheaf.{0}} {scope : Telescope context count}
    {registry : Conversions} {term : ParameterRaw scope} {typed : Typed scope} (accepted : term.infer registry = some typed)
    (target : Telescope new newCount) (change : Map new context)
    (ready : ∀ output : NativeJudgement false target (typed.checked.member.pull change),
      output.formation = .pull typed.checked.derivation.formation change → output.tree = term.ruleTree →
        ParameterQuotationReady registry output) :
    ∃ raw : ParameterRaw target, ∃ rebuilt : Typed target,
      raw.CutFreeSyntax ∧ raw.infer registry = some rebuilt ∧
        rebuilt.inferredMember = ⟨typed.type.reindex change, typed.checked.member.pull change,
          .pull typed.checked.derivation.formation change⟩ ∧ raw.ruleTree = term.ruleTree := by
  obtain ⟨output, formation, tree⟩ := infer_cutFreeAlong accepted target change
  obtain ⟨⟨tests⟩, identity, explicit⟩ := ready output formation tree
  let quoted := (ParameterQuotePlan.construct output tests identity explicit).emit
  exact ⟨quoted.term, quoted.typed, quoted.cutFree, quoted.recheck,
    quoted.reading.trans (congrArg (InferredMember.mk (typed.type.reindex change) (typed.checked.member.pull change)) formation),
    quoted.tree.trans tree⟩

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.ParameterRaw

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.ParameterCutQuotationObstruction

open FormationCompiler (Derivation)
open MixedSubstitution (Code)
open NativeJudgement (RuleTree)
open PresheafNat (fibrantNat terminal)
open ScheduledRussellProducts (Small)

def reject : Conversions where
  query _ _ := none

private abbrev scope := Telescope.empty terminal
private abbrev bodyScope := Telescope.term scope fibrantNat
private abbrev cut := Code.factor scope (Map.identityMap terminal)

def source : ParameterRaw scope :=
  .substitute scope cut (.lambda (.given fibrantNat) (.variable bodyScope 0))

def sourceReading : Typed scope :=
  .substitute scope cut (.lambda (.given fibrantNat) (.reference bodyScope 0))

theorem accepted : source.infer reject = some sourceReading :=
  (ParameterRaw.infer_iff _ _ _).mpr (.substitute scope cut (.lambda (.given fibrantNat) (.variable bodyScope 0)))

private def lambdaHead : RuleTree → Bool
  | .node .lambda _ => true
  | _ => false

private def pullHead {context : Presheaf.{0}} {type : Small context} : Derivation context type → Bool
  | .pull _ _ => true
  | _ => false

private theorem lambda_without_cut_or_query {context : Presheaf.{0}} {scope : Telescope context count}
    {term : ParameterRaw scope} {typed : Typed scope}
    (read : ParameterElaborates reject term typed) (noCut : term.CutFreeSyntax)
    (shape : lambdaHead term.ruleTree = true) : pullHead typed.inferredMember.formation = false := by
  cases read with
  | lambda _ _ => rfl
  | substitute _ _ _ => exact noCut.elim
  | ascribe _ _ chosen => simp [Typed.coerceTo, reject] at chosen
  | _ => simp only [ParameterRaw.ruleTree, lambdaHead, Bool.false_eq_true] at shape

/-- A successful raw read alone does not guarantee a cut-free raw
term at the exact recorded formation and rule tree. A lambda under an
explicit identity cut checks without a query. Its recorded formation
starts with a pull, whereas a cut-free lambda read without queries
starts with a product constructor. -/
theorem no_exact_cut_free_replacement :
    ¬ ∃ target : ParameterRaw scope, ∃ rebuilt : Typed scope,
      target.CutFreeSyntax ∧ target.infer reject = some rebuilt ∧
        rebuilt.inferredMember = sourceReading.inferredMember ∧ target.ruleTree = source.ruleTree := by
  rintro ⟨target, rebuilt, noCut, checked, exactReading, sameTree⟩
  have shape : lambdaHead target.ruleTree = true := congrArg lambdaHead sameTree
  have pulled : pullHead rebuilt.inferredMember.formation = true :=
    congrArg (fun seen : InferredMember terminal => pullHead seen.formation) exactReading
  have unpulled := lambda_without_cut_or_query (ParameterRaw.infer_sound checked) noCut shape
  exact Bool.noConfusion (unpulled.symm.trans pulled)

/-- Native cut elimination still succeeds, but its actual output fails the
explicit query condition needed to re-emit it through the same registry. -/
theorem native_elimination_requires_conversion_query :
    ∃ output : NativeJudgement false scope sourceReading.checked.member,
      output.formation = sourceReading.checked.derivation.formation ∧ output.tree = source.ruleTree ∧
        ¬ NativeJudgement.ExplicitQueries reject output := by
  let sourceProof : NativeJudgement true scope sourceReading.checked.member :=
    .substitute rfl cut (.lambda (.given fibrantNat) (.variable bodyScope 0))
  refine ⟨sourceProof.eliminate, sourceProof.eliminate_formation, sourceProof.eliminate_tree, ?_⟩
  intro ready
  simp only [sourceProof, NativeJudgement.eliminate, NativeJudgement.eliminateAlong] at ready
  erw [NativeJudgement.explicitQueries_finish] at ready
  have impossible := ready.2
  change none = some _ at impossible
  cases impossible
  case agrees => exact pi_substitute_lambda _ _ _ _ (Section.recover_compares _ _)

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.ParameterCutQuotationObstruction
