import CubicalLexicalDirectSelectedEndpointRepairObstruction
import CubicalLexicalDirectSelectedAscriptionConfluence

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open SimpleFunctions (ReductionJoin ReductionPath)
open Lexical (SubstitutionContext)

variable {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
variable {decls : VariableDeclarations scope} {host : Host}

/-- A named, checked endpoint residual with its actual originating
fork. Several certificates can share a beta representative, even
when their original redices or written substitution scripts differ. -/
structure NamedEndpointCertificate (host : Host) (beta : CutSource scope decls)
    (written : Expr .formation count scope.dimensionCount) where
  label : Nat
  fromBeta : CutSource scope decls
  fork : CheckedEndpointFork host fromBeta (.ascribeBuilt written (.name label))
  scripts : ScriptEquivalent fromBeta beta

def NamedEndpointCertificate.ascribed {beta : CutSource scope decls} {written}
    (certificate : NamedEndpointCertificate host beta written) : CutSource scope decls :=
  .ascribeBuilt written (.name certificate.label)

private theorem namedEndpoint_betaWeight {beta : CutSource scope decls} {written}
    (certificate : NamedEndpointCertificate host beta written) : 3 ≤ certificate.fromBeta.reductionWeight := by
  have shape := certificate.fork.betaShape
  exact (congrArg (fun term => 3 ≤ term.reductionWeight) shape).mpr
    (Nat.succ_le_succ (Nat.succ_le_succ (reductionWeight_pos certificate.fork.line)))

theorem NamedEndpointCertificate.original_repair {beta : CutSource scope decls} {written}
    (certificate : NamedEndpointCertificate host beta written) :
    (endpointRepairAfterAscriptionRules host).moves beta certificate.ascribed :=
  endpointRepairAfterAscription_includesRepair
    ⟨certificate.fromBeta, .toEndpoint certificate.fork
      (Nat.le_trans (by decide : 2 ≤ 3) (namedEndpoint_betaWeight certificate)), certificate.scripts⟩

/-- Under a fixed written annotation, resolve two certified named
residuals by using a strictly smaller name or an actually erasable
representative. Both variants remember their common old beta. -/
inductive NamedEndpointRepairRoot (host : Host) : {c : Presheaf.{0}} → {n : Nat} →
    {s : Telescope c n} → {ds : VariableDeclarations s} → CutSource s ds → CutSource s ds → Prop
  | ascribed {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {ds : VariableDeclarations s}
      {beta : CutSource s ds} {written : Expr .formation n s.dimensionCount}
      (first next : NamedEndpointCertificate host beta written) (less : next.label < first.label) :
      NamedEndpointRepairRoot host first.ascribed next.ascribed
  | bare {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {ds : VariableDeclarations s}
      {beta : CutSource s ds} {written : Expr .formation n s.dimensionCount}
      (first next : NamedEndpointCertificate host beta written)
      (erase : IdentityAscriptionRoot host next.ascribed (.name next.label)) :
      NamedEndpointRepairRoot host first.ascribed (.name next.label)

def namedEndpointRepairRules (host : Host) : RootRelation := ⟨NamedEndpointRepairRoot host⟩

private def primitiveLabelCost : {c : Presheaf.{0}} → {n : Nat} → {s : Telescope c n} →
    {ds : VariableDeclarations s} → CutSource s ds → Nat
  | _, _, _, _, .name label => label
  | _, _, _, _, .ascribe _ _ | _, _, _, _, .ascribeCode _ _ | _, _, _, _, .variable _ => 0
  | _, _, _, _, .ascribeBuilt _ child | _, _, _, _, .ascribeBuiltCode _ child
  | _, _, _, _, .first child | _, _, _, _, .second child | _, _, _, _, .pathApply child _
  | _, _, _, _, .unglue child | _, _, _, _, .cut _ child | _, _, _, _, .lambda _ child
  | _, _, _, _, .pathAbstract child => primitiveLabelCost child
  | _, _, _, _, .apply left right | _, _, _, _, .pair _ _ left right | _, _, _, _, .glue _ left right =>
    primitiveLabelCost left + primitiveLabelCost right
  | _, _, _, _, .pathAt _ lower upper body => primitiveLabelCost lower + primitiveLabelCost upper + primitiveLabelCost body
  | _, _, _, _, .compose _ cap _ walls => primitiveLabelCost cap + wallWeight (fun i => primitiveLabelCost (walls i))

def namedEndpointRank (term : CutSource scope decls) : Nat × Nat :=
  (term.reductionWeight, primitiveLabelCost term)

private theorem contextual_rank_cases {first next : CutSource scope decls}
    (step : ContextStep (namedEndpointRepairRules host) first next) :
    next.reductionWeight < first.reductionWeight ∨
      (next.reductionWeight = first.reductionWeight ∧ primitiveLabelCost next < primitiveLabelCost first) := by
  induction step with
  | root root =>
    cases root with
    | ascribed first next smaller => exact .inr ⟨rfl, smaller⟩
    | bare first next erase => exact .inl (by decide : 1 < 2)
  | @composeWall _ _ _ _ _ _ _ _ before after index _ others ih =>
    rcases ih with smaller | ⟨same, smaller⟩
    · have smallerSum := wallWeight_lt_at index smaller (fun i different => congrArg reductionWeight (others i different))
      left
      simp only [reductionWeight]
      omega
    · have sameWeights : (fun i => (after i).reductionWeight) = fun i => (before i).reductionWeight := by
        funext i
        by_cases selected : i = index
        · subst i
          exact same
        · exact congrArg reductionWeight (others i selected).symm
      have smallerSum := wallWeight_lt_at index smaller (fun i different => congrArg primitiveLabelCost (others i different))
      right
      simp only [reductionWeight, primitiveLabelCost, sameWeights, true_and]
      omega
  | _ =>
    rename_i ih
    rcases ih with smaller | ⟨same, smaller⟩
    · left
      simp only [reductionWeight]
      omega
    · right
      constructor <;> simp only [reductionWeight, primitiveLabelCost] <;> omega

theorem namedEndpointRepair_rank_lt {first next : CutSource scope decls}
    (move : ContextStep (namedEndpointRepairRules host) first next) :
    Prod.Lex Nat.lt Nat.lt (namedEndpointRank next) (namedEndpointRank first) := by
  rcases contextual_rank_cases move with lower | ⟨weights, lower⟩
  · exact .left _ _ lower
  · change Prod.Lex Nat.lt Nat.lt (next.reductionWeight, primitiveLabelCost next) (first.reductionWeight, primitiveLabelCost first)
    rw [weights]
    exact .right _ lower

private theorem primitiveLabelCost_script {first next : CutSource scope decls} (same : ScriptEquivalent first next) :
    primitiveLabelCost first = primitiveLabelCost next := by
  induction same with
  | symm _ ih => exact ih.symm
  | trans _ _ prior next => exact prior.trans next
  | compose _ _ _ _ cap walls => simp only [primitiveLabelCost, cap, funext walls]
  | _ => simp_all only [primitiveLabelCost] <;> rfl

private def namedEndpointScriptRank : ScriptClass scope decls → Nat × Nat :=
  Quotient.lift namedEndpointRank (fun _ _ scripts => Prod.ext scripts.weight_eq (primitiveLabelCost_script scripts))

theorem namedEndpointRepair_quotient_stronglyNormalizing (host : Host) :
    WellFounded (fun next first : ScriptClass scope decls => QuotientScriptStep (namedEndpointRepairRules host) first next) := by
  refine Subrelation.wf ?_ (InvImage.wf namedEndpointScriptRank (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf)
  rintro _ _ ⟨_, _, step, rfl, rfl⟩
  exact namedEndpointRepair_rank_lt step

namespace PrincipalSelectionProfile

variable (profile : PrincipalSelectionProfile host)

def withNamedEndpointRepairs : RootRelation :=
  ⟨fun first next => profile.withOuterEndpointRepairs.moves first next ∨ NamedEndpointRepairRoot host first next⟩

private theorem includesEndpointNameIdentity {first next : CutSource scope decls}
    (erase : IdentityAscriptionRoot host first next) : profile.withOuterEndpointRepairs.moves first next :=
  .inl (.inl (.inl (profile.selectedAscription_moves_iff.mpr (.inr (.inl (.inl erase))))))

/-- No observation equality is used as a conversion. The new edge
expands through the two original endpoint repairs and, for a bare
target, the original ordinary identity erasure. -/
theorem expandNamedEndpointRepair {first next : CutSource scope decls}
    (move : NamedEndpointRepairRoot host first next) :
    SourceConversion profile.withOuterEndpointRepairs first next := by
  cases move with
  | ascribed first next _ =>
    exact .more (.inr (.root (.inr first.original_repair))) (.single (.inl (.root (.inr next.original_repair))))
  | bare first next erase =>
    exact .more (.inr (.root (.inr first.original_repair))) (.more (.inl (.root (.inr next.original_repair)))
      (.single (.inl (.root (profile.includesEndpointNameIdentity erase)))))

theorem withNamedEndpointRepairs_sound : RootSound profile.withNamedEndpointRepairs host := by
  intro _ _ _ _ _ _ move
  rcases move with original | named
  · exact profile.outerEndpointRepairs_sound original
  · exact (profile.expandNamedEndpointRepair named).toEquality profile.outerEndpointRepairs_sound

theorem namedEndpointRepair_conversion_iff (first next : CutSource scope decls) :
    SourceConversion profile.withNamedEndpointRepairs first next ↔ SourceConversion profile.withOuterEndpointRepairs first next := by
  constructor
  · apply SourceConversion.convert_via_roots
    intro _ _ _ _ _ _ move
    rcases move with original | named
    · exact .single (.inl (.root original))
    · exact profile.expandNamedEndpointRepair named
  · exact SourceConversion.convert_via_roots (rule := profile.withOuterEndpointRepairs)
      (targetRule := profile.withNamedEndpointRepairs) (fun move => .single (.inl (.root (.inl move))))

theorem namedEndpointRepair_scriptConversion_iff (first next : ScriptClass scope decls) :
    ScriptClassConversion profile.withNamedEndpointRepairs first next ↔
      ScriptClassConversion profile.withOuterEndpointRepairs first next := by
  apply scriptClassConversion_iff_of_root_expansions (old := profile.withOuterEndpointRepairs)
    (extended := profile.withNamedEndpointRepairs)
  · intro _ _ _ _ _ _ move
    exact .inl move
  · intro _ _ _ _ _ _ move
    rcases move with original | named
    · exact .single (.inl (.root (.inl original)))
    · exact SourceConversion.convert_via_roots (rule := profile.withOuterEndpointRepairs)
        (targetRule := withScriptChanges profile.withOuterEndpointRepairs)
        (fun root => .single (.inl (.root (.inl root)))) (profile.expandNamedEndpointRepair named)

end PrincipalSelectionProfile

/-- The two written representations considered by the finite
selector. An erased representative carries the actual identity
erasure that the host accepted. -/
inductive NamedEndpointRepresentative (host : Host) (beta : CutSource scope decls)
    (written : Expr .formation count scope.dimensionCount) where
  | ascribed (entry : NamedEndpointCertificate host beta written)
  | bare (entry : NamedEndpointCertificate host beta written)
      (erase : IdentityAscriptionRoot host entry.ascribed (.name entry.label))

namespace NamedEndpointRepresentative

variable {beta : CutSource scope decls} {written : Expr .formation count scope.dimensionCount}

def term : NamedEndpointRepresentative host beta written → CutSource scope decls
  | .ascribed entry => entry.ascribed
  | .bare entry _ => .name entry.label

def key : NamedEndpointRepresentative host beta written → Nat × Nat
  | .ascribed entry => (2, entry.label)
  | .bare entry _ => (1, entry.label)

private def keyLE (first next : Nat × Nat) : Prop :=
  first.1 < next.1 ∨ first.1 = next.1 ∧ first.2 ≤ next.2

private instance (first next : Nat × Nat) : Decidable (keyLE first next) := by
  unfold keyLE
  infer_instance

private theorem keyLE_refl (key : Nat × Nat) : keyLE key key := .inr ⟨rfl, Nat.le_refl _⟩

private theorem keyLE_trans {a b c : Nat × Nat} (first : keyLE a b) (next : keyLE b c) : keyLE a c := by
  rcases first with first | ⟨weight, before⟩ <;> rcases next with next | ⟨same, after⟩
  · exact .inl (Nat.lt_trans first next)
  · exact .inl (same ▸ first)
  · exact .inl (weight ▸ next)
  · exact .inr ⟨weight.trans same, Nat.le_trans before after⟩

private theorem keyLE_reverse {a b : Nat × Nat} (failed : ¬ keyLE a b) : keyLE b a := by
  unfold keyLE at *
  omega

private def prefer (first next : NamedEndpointRepresentative host beta written) :
    NamedEndpointRepresentative host beta written :=
  if keyLE first.key next.key then first else next

private theorem prefer_bounds (first next : NamedEndpointRepresentative host beta written) :
    keyLE (prefer first next).key first.key ∧ keyLE (prefer first next).key next.key := by
  unfold prefer
  split
  · exact ⟨keyLE_refl _, ‹keyLE first.key next.key›⟩
  · exact ⟨keyLE_reverse ‹¬ keyLE first.key next.key›, keyLE_refl _⟩

private def minimum (seed : NamedEndpointRepresentative host beta written) :
    List (NamedEndpointRepresentative host beta written) → NamedEndpointRepresentative host beta written
  | [] => seed
  | head :: rest => minimum (prefer seed head) rest

private theorem minimum_bounds (seed : NamedEndpointRepresentative host beta written)
    (candidates : List (NamedEndpointRepresentative host beta written)) :
    keyLE (minimum seed candidates).key seed.key ∧ ∀ candidate ∈ candidates,
      keyLE (minimum seed candidates).key candidate.key := by
  induction candidates generalizing seed with
  | nil => exact ⟨keyLE_refl _, fun _ absent => (List.not_mem_nil absent).elim⟩
  | cons first rest ih =>
    obtain ⟨preferred, later⟩ := ih (prefer seed first)
    obtain ⟨beforeSeed, beforeFirst⟩ := prefer_bounds seed first
    refine ⟨keyLE_trans preferred beforeSeed, fun candidate listed => ?_⟩
    rcases List.mem_cons.mp listed with rfl | inTail
    · exact keyLE_trans preferred beforeFirst
    · exact later candidate inTail

private theorem minimum_mem (seed : NamedEndpointRepresentative host beta written)
    (candidates : List (NamedEndpointRepresentative host beta written)) :
    minimum seed candidates ∈ seed :: candidates := by
  induction candidates generalizing seed with
  | nil => exact List.mem_cons_self
  | cons head tail ih =>
    have member := ih (prefer seed head)
    change minimum (prefer seed head) tail ∈ seed :: head :: tail
    rcases List.mem_cons.mp member with picked | later
    · rw [picked]
      unfold prefer
      split <;> simp
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ later)

private theorem ascribedSelection_is_identity (profile : PrincipalSelectionProfile host)
    {source target : CutSource scope decls}
    (move : profile.selectedAscriptionRules.moves (.ascribeBuilt written source) target) :
    target = source ∧ IdentityAscriptionRoot host (.ascribeBuilt written source) source := by
  rcases profile.selectedAscription_moves_iff.mp move with principal | administrative
  · cases profile.selected_principal principal
  · rcases administrative with (type | code) | exposure
    · cases type with
      | erase formed checked chosen => exact ⟨rfl, .erase formed checked chosen⟩
    · cases code
    · cases exposure

/-- Run the real host identity test at a certified residual. -/
def candidate (profile : PrincipalSelectionProfile host) (entry : NamedEndpointCertificate host beta written) :
    NamedEndpointRepresentative host beta written :=
  match profile.selectedAscriptionSelector.next entry.ascribed with
  | some found => .bare entry (ascribedSelection_is_identity profile found.property).2
  | none => .ascribed entry

theorem candidate_ifErased (profile : PrincipalSelectionProfile host) (entry : NamedEndpointCertificate host beta written)
    (erase : IdentityAscriptionRoot host entry.ascribed (.name entry.label)) :
    candidate profile entry = .bare entry erase := by
  unfold candidate
  split
  · rfl
  · rename_i denied
    exact (profile.selectedAscriptionSelector.exhausted entry.ascribed denied _
      (profile.selectedAscription_moves_iff.mpr (.inr (.inl (.inl erase))))).elim

/-- Prefer a checked bare representative, then the smallest label
among the finite candidates of the selected length. -/
def select (profile : PrincipalSelectionProfile host) (seed : NamedEndpointCertificate host beta written)
    (others : List (NamedEndpointCertificate host beta written)) : NamedEndpointRepresentative host beta written :=
  minimum (candidate profile seed) (others.map (candidate profile))

private theorem select_bounds (profile : PrincipalSelectionProfile host) (seed : NamedEndpointCertificate host beta written)
    (others : List (NamedEndpointCertificate host beta written))
    {entry : NamedEndpointCertificate host beta written} (included : entry ∈ seed :: others) :
    keyLE (select profile seed others).key (candidate profile entry).key := by
  obtain ⟨first, rest⟩ := minimum_bounds (candidate profile seed) (others.map (candidate profile))
  rcases List.mem_cons.mp included with rfl | later
  · exact first
  · exact rest _ (List.mem_map.mpr ⟨_, later, rfl⟩)

theorem select_from_certified_list (profile : PrincipalSelectionProfile host) (seed : NamedEndpointCertificate host beta written)
    (others : List (NamedEndpointCertificate host beta written)) :
    ∃ entry ∈ seed :: others, select profile seed others = candidate profile entry := by
  have appears := minimum_mem (candidate profile seed) (others.map (candidate profile))
  have actual : select profile seed others ∈ (seed :: others).map (candidate profile) := appears
  obtain ⟨entry, listed, exact⟩ := List.mem_map.mp actual
  exact ⟨entry, listed, exact.symm⟩

private theorem term_eq_of_key {first next : NamedEndpointRepresentative host beta written}
    (same : first.key = next.key) : first.term = next.term := by
  have labels := congrArg Prod.snd same
  cases first <;> cases next
  · exact congrArg (fun label => CutSource.ascribeBuilt written (.name label)) labels
  · cases congrArg Prod.fst same
  · cases congrArg Prod.fst same
  · exact congrArg CutSource.name labels

/-- The selected written term depends on which certificates are
listed, with no dependence on list order or the initial entry. -/
theorem select_order_independent (profile : PrincipalSelectionProfile host)
    (seed nextSeed : NamedEndpointCertificate host beta written)
    (others nextOthers : List (NamedEndpointCertificate host beta written))
    (same : ∀ entry, entry ∈ seed :: others ↔ entry ∈ nextSeed :: nextOthers) :
    (select profile seed others).term = (select profile nextSeed nextOthers).term := by
  obtain ⟨old, inOld, fromOld⟩ := select_from_certified_list profile seed others
  obtain ⟨next, inNext, fromNext⟩ := select_from_certified_list profile nextSeed nextOthers
  have lower := select_bounds profile seed others ((same next).mpr inNext)
  have upper := select_bounds profile nextSeed nextOthers ((same old).mp inOld)
  rw [← fromNext] at lower
  rw [← fromOld] at upper
  apply term_eq_of_key
  rcases lower with smaller | ⟨lengths, lower⟩ <;> rcases upper with larger | ⟨same, upper⟩
  · exact (Nat.lt_asymm smaller larger).elim
  · omega
  · omega
  · exact Prod.ext lengths (Nat.le_antisymm lower upper)

/-- Every listed residual strictly reduces to the one selected
representative, except when it already is that written term. -/
theorem select_directed (profile : PrincipalSelectionProfile host) (seed : NamedEndpointCertificate host beta written)
    (others : List (NamedEndpointCertificate host beta written))
    {entry : NamedEndpointCertificate host beta written} (included : entry ∈ seed :: others) :
    ContextSteps profile.withNamedEndpointRepairs entry.ascribed (select profile seed others).term := by
  have bound := select_bounds profile seed others included
  generalize chosen : select profile seed others = representative at bound ⊢
  cases representative with
  | bare target erase => exact .single (.root (.inr (.bare entry target erase)))
  | ascribed target =>
    have less : target.label ≤ entry.label := by
      unfold candidate at bound
      split at bound <;> simp only [key, keyLE] at bound <;> omega
    rcases Nat.lt_or_eq_of_le less with strictly | equal
    · exact .single (.root (.inr (.ascribed entry target strictly)))
    · have same := congrArg (fun label => CutSource.ascribeBuilt (decls := decls) written (.name label)) equal
      change ContextSteps profile.withNamedEndpointRepairs entry.ascribed target.ascribed
      change target.ascribed = entry.ascribed at same
      rw [same]
      exact .refl _

/-- Each listed original oriented repair, including an unselected
one, reaches the same actual written representative. -/
theorem select_joins_list (profile : PrincipalSelectionProfile host) (seed : NamedEndpointCertificate host beta written)
    (others : List (NamedEndpointCertificate host beta written))
    {first next : NamedEndpointCertificate host beta written} (left : first ∈ seed :: others) (right : next ∈ seed :: others) :
    ReductionJoin (ContextStep profile.withNamedEndpointRepairs) first.ascribed next.ascribed :=
  ⟨_, select_directed profile seed others left, select_directed profile seed others right⟩

private theorem typeErasure_equality {first next : CutSource scope decls}
    (erase : IdentityAscriptionRoot host first next) : ContextualEquality host first next := by
  obtain ⟨checked⟩ := erase.exact
  exact .principal checked

/-- If a listed endpoint has already erased its annotation, the
selected representative is bare too. Any remaining comparison
uses the existing checked name alias between exact readings. -/
theorem select_after_identity (profile : PrincipalSelectionProfile host) (seed : NamedEndpointCertificate host beta written)
    (others : List (NamedEndpointCertificate host beta written))
    {entry : NamedEndpointCertificate host beta written} (included : entry ∈ seed :: others)
    (erase : IdentityAscriptionRoot host entry.ascribed (.name entry.label)) :
    ContextSteps profile.withNamedEndpointRepairs (.name entry.label) (select profile seed others).term := by
  have bound := select_bounds profile seed others included
  rw [candidate_ifErased profile entry erase] at bound
  generalize chosen : select profile seed others = representative at bound ⊢
  cases representative with
  | ascribed target => simp [key, keyLE] at bound
  | bare target targetErase =>
    have smaller : target.label ≤ entry.label := by simpa [keyLE, key] using bound
    rcases Nat.lt_or_eq_of_le smaller with strict | equal
    · have ascribed : ContextualEquality host entry.ascribed target.ascribed :=
        (endpointRepairAfterAscription_sound host entry.original_repair).symm.trans
          (endpointRepairAfterAscription_sound host target.original_repair)
      have bareReads : ContextualEquality host (.name entry.label) (.name target.label) :=
        (typeErasure_equality erase).symm.trans (ascribed.trans (typeErasure_equality targetErase))
      obtain ⟨first⟩ := erase.exact
      obtain ⟨_, nextAt, exactRead⟩ := bareReads.transport first.targetAt
      exact .single (.root (.inl (.inl (.inl (.inr (.alias strict first.targetAt nextAt exactRead))))))
    · simp only [term, equal]
      exact .refl _

theorem select_identity_peak (profile : PrincipalSelectionProfile host) (seed : NamedEndpointCertificate host beta written)
    (others : List (NamedEndpointCertificate host beta written))
    {entry : NamedEndpointCertificate host beta written} (included : entry ∈ seed :: others)
    (erase : IdentityAscriptionRoot host entry.ascribed (.name entry.label)) :
    ReductionJoin (ContextStep profile.withNamedEndpointRepairs) (.name entry.label) (select profile seed others).term :=
  ⟨_, select_after_identity profile seed others included erase, .refl _⟩

end NamedEndpointRepresentative

private def rootLabel (term : CutSource scope decls) : Option Nat :=
  match term with
  | .name label => some label
  | _ => none

private theorem rootLabel_script {first next : CutSource scope decls} (scripts : ScriptEquivalent first next) :
    rootLabel first = rootLabel next := by
  induction scripts with
  | symm _ same => exact same.symm
  | trans _ _ first next => exact first.trans next
  | _ => rfl

private theorem script_from_named {next : CutSource scope decls} {label : Nat}
    (scripts : ScriptEquivalent (.name label) next) : next = .name label := by
  have reads := rootLabel_script scripts
  cases next <;> simp_all [rootLabel]

private theorem certificateOfOuterRepair {beta : CutSource scope decls} {written} {label : Nat}
    (root : (endpointRepairAfterAscriptionRules host).moves beta (.ascribeBuilt written (.name label))) :
    ∃ certificate : NamedEndpointCertificate host beta written, certificate.label = label := by
  obtain ⟨original, rewritten, ⟨literal, repair, originalScripts⟩, changes, finalScripts⟩ := root
  cases repair with
  | toEndpoint fork _ =>
    have fromCut := originalScripts
    rw [fork.betaShape] at fromCut
    obtain ⟨_, _, _, cutShape, _, _⟩ := fromCut.cutShape _
    have terminal : ∀ next, ¬ CheckedOuterAscriptionStep host original next := by
      rw [cutShape]
      intro _ step
      cases step with
      | alias move => cases move
    have same := ReductionPath.eq_of_normal terminal changes
    exact ⟨⟨label, _, fork, originalScripts.trans (same.symm ▸ finalScripts)⟩, rfl⟩
  | toBeta fork _ =>
    have shape := fork.betaShape
    cases shape

/-- Recover a named certificate from the original quotient step
without fixing the beta representative's written substitution script. -/
theorem namedEndpointCertificate_fromQuotient (profile : PrincipalSelectionProfile host) (ctx : SubstitutionContext)
    {body : CutSource ctx.source ctx.sourceDecls}
    {written : Expr .formation ctx.m ctx.target.dimensionCount} {label : Nat}
    (step : QuotientScriptStep profile.withOuterEndpointRepairs (scriptClass (.cut ctx body))
      (scriptClass (.ascribeBuilt (decls := ctx.targetDecls) written (.name label)))) :
    ∃ certificate : NamedEndpointCertificate host (.cut ctx body) written, certificate.label = label := by
  obtain ⟨source, target, actual, firstClass, nextClass⟩ := step
  have left : ScriptEquivalent (.cut ctx body) source := Quotient.exact firstClass.symm
  have right : ScriptEquivalent (.ascribeBuilt written (.name label)) target := Quotient.exact nextClass.symm
  obtain ⟨_, _, _, cutShape, _, _⟩ := left.cutShape ctx
  obtain ⟨child, rfl, childScripts⟩ := right.ascriptionShape
  have sameName := script_from_named childScripts
  subst child
  have outer : (endpointRepairAfterAscriptionRules host).moves source (.ascribeBuilt written (.name label)) := by
    rw [cutShape] at actual
    rcases actual.cut_view with move | ⟨_, _, impossible⟩
    ·
      rcases move with ((original | name) | spelling) | repair
      · rcases profile.selectedAscription_moves_iff.mp original with selected | administration
        · cases profile.selected_principal selected
        · rcases administration with (ordinary | code) | exposure
          · cases ordinary
          · cases code
          · cases exposure
      · cases name
      · cases spelling
      · exact cutShape.symm ▸ repair
    · cases impossible
  obtain ⟨certificate, labelEq⟩ := certificateOfOuterRepair outer
  exact ⟨⟨certificate.label, certificate.fromBeta, certificate.fork, certificate.scripts.trans left.symm⟩, labelEq⟩

private noncomputable def comparisonProfile (host : Host) : PrincipalSelectionProfile host := by
  classical
  exact ⟨⟨⟨fun _ _ => inferInstance, fun _ _ _ => inferInstance⟩, fun _ => none, fun _ _ _ _ => []⟩, fun _ => []⟩

/-- The previously verified same-beta counterexample recovers two
real certificates from its actual old quotient steps. The finite
selector builds a common directed written representative for them. -/
theorem actual_shared_beta_finite_repair :
    ∃ (host : Host) (profile : PrincipalSelectionProfile host)
      (ds : VariableDeclarations (Telescope.empty PresheafNat.terminal))
      (beta : CutSource (Telescope.empty PresheafNat.terminal) ds)
      (written : Expr .formation 0 (Telescope.empty PresheafNat.terminal).dimensionCount)
      (left right : NamedEndpointCertificate host beta written),
      left.label = 7 ∧ right.label = 8 ∧
      (¬ ReductionJoin (QuotientScriptStep profile.withOuterEndpointRepairs)
        (scriptClass left.ascribed) (scriptClass right.ascribed)) ∧
      ReductionJoin (ContextStep profile.withNamedEndpointRepairs) left.ascribed right.ascribed := by
  obtain ⟨first, next, _, old⟩ :=
    EndpointRepairSharedBetaExample.actual_shared_beta_nonconfluence (comparisonProfile _)
  obtain ⟨left, leftLabel⟩ := namedEndpointCertificate_fromQuotient (comparisonProfile _) _ first
  obtain ⟨right, rightLabel⟩ := namedEndpointCertificate_fromQuotient (comparisonProfile _) _ next
  refine ⟨_, comparisonProfile _, _, _, _, left, right, leftLabel, rightLabel, ?_, ?_⟩
  · simp only [NamedEndpointCertificate.ascribed, leftLabel, rightLabel]
    exact old
  · exact NamedEndpointRepresentative.select_joins_list (comparisonProfile _) left [right] (by simp) (by simp)

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource
