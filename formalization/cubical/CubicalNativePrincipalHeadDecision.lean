import CubicalNativeNatReductionSearch
import CubicalParameterFullWallSearch

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.NativeCutProof.NatNormalization

open FormationCompiler (Derivation)
open NativeJudgement.StepSearch (Answer Inspection)
open RecursiveSystemTerms (pack)
open RecursiveSystemTerms.DependentNat (Methods natural naturalForm terminalMap zero zeroProof successorProof eliminateProof
  zeroReduct successorReduct stepIndex stepScope)
open RecursiveSystemTerms.DependentNat.Scoped (Read)
open ScheduledRussellProducts (Small)

namespace PrincipalHeadDecision

private structure FormationTag where
  context : Presheaf.{0}
  type : Small context
  formation : Derivation context type

private def tag {c : Presheaf.{0}} {A : Small c} (form : Derivation c A) : FormationTag :=
  ⟨c, A, form⟩

private theorem tag_injective {c : Presheaf.{0}} {A : Small c} {first next : Derivation c A}
    (same : tag first = tag next) : first = next :=
  eq_of_heq (FormationTag.mk.inj same).2.2

private def bodyTag {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {A : Small c} {a : Section A} :
    NativeJudgement true s a → Option FormationTag
  | .lambda _ body => some (tag body.formation)
  | _ => none

private def leftTag {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {A : Small c} {a : Section A} :
    NativeJudgement true s a → Option FormationTag
  | .pair _ left _ => some (tag left.formation)
  | _ => none

private def rightTag {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {A : Small c} {a : Section A} :
    NativeJudgement true s a → Option FormationTag
  | .pair _ _ right => some (tag right.formation)
  | _ => none

private def ordinaryFormation {c : Presheaf.{0}} {n : Nat} {s : Telescope c n}
    {A : Small c} {a : Section A} : NativeJudgement true s a → Prop
  | .apply form head _ => bodyTag head = some (tag form)
  | .first form head => leftTag head = some (tag form)
  | .second (pair := value) tail head => rightTag head = some (tag (.pull tail (sigmaFirst value).member))
  | _ => True

private theorem allowCuts_form {c : Presheaf.{0}} {n : Nat} {s : Telescope c n}
    {A : Small c} {a : Section A} (proof : NativeJudgement false s a) :
    proof.allowCuts.formation = proof.formation := by
  rw [← proof.allowCuts.eliminate_formation, NativeJudgement.allowCuts_eliminate]

private theorem packedOrdinaryFormation {c : Presheaf.{0}} {n : Nat} {s : Telescope c n}
    {first next : NativeCutProof s}
    (step : (((ComputedPathBeta first next ∨ OrdinaryBeta first next) ∨ DeclaredPathRoot first next) ∨
      (GlueBeta first next ∨ KanFullBeta first next)) ∨ LeafRoot first next) : ordinaryFormation first.proof := by
  rcases step with (((computed | ordinary) | declared) | (glue | kan)) | nat
  · cases computed; exact True.intro
  · cases ordinary with
    | lambda head premise operand code =>
      exact congrArg (fun form => some (tag form)) (allowCuts_form premise)
    | first tail left right =>
      exact congrArg (fun form => some (tag form)) (allowCuts_form left)
    | @second domain family leftValue rightValue tail left right selected =>
      have same := congrArg (fun member => tag (.pull tail member)) (sigma_beta_first leftValue rightValue)
      exact congrArg some ((congrArg tag ((allowCuts_form right).trans selected)).trans same.symm)
  · cases declared <;> exact True.intro
  · cases glue <;> exact True.intro
  · cases kan; exact True.intro
  · cases nat <;> rfl

private theorem strategyOrdinaryFormation {c : Presheaf.{0}} {n : Nat} {s : Telescope c n}
    {A : Small c} {a : Section A} {first next : NativeJudgement true s a}
    (edge : strategyRoots.moves first next) : ordinaryFormation first :=
  packedOrdinaryFormation (first := pack first) (next := pack next) edge

private def toAligned {roots : PackedRoots} {c : Presheaf.{0}} {n : Nat} {s : Telescope c n}
    {A : Small c} {a : Section A} (first : NativeJudgement true s a) (next : NativeCutProof s)
    (same : (pack first).inferredMember = next.inferredMember) (step : roots.moves (pack first) next) :
    {target : NativeJudgement true s a // roots.align.moves first target} := by
  obtain ⟨B, b, proof⟩ := next
  have fields := InferredMember.mk.inj same
  have type : A = B := fields.1
  subst B
  have value : a = b := eq_of_heq fields.2.1
  subst b
  exact ⟨proof, step⟩

private def ordinaryAnswer {c : Presheaf.{0}} {n : Nat} {s : Telescope c n}
    {A : Small c} {a : Section A} {first : NativeJudgement true s a} {next : NativeCutProof s}
    (step : OrdinaryBeta (pack first) next) : Inspection strategyRoots.moves first :=
  let moved := toAligned (roots := ordinaryPackedRoots) first next step.preserves_inferredMember step
  .found ⟨moved.val, .inl (.inl (.inl (.inr moved.property)))⟩

variable {c : Presheaf.{0}} {n : Nat} {s : Telescope c n}
  {domain : Small c} {family : Small domain.family.total}

/-- For an actual cut-free lambda and operand, the literal selected
codomain formation is the only principal test. A successful check
builds the mixed cut from the actual argument map. -/
def lambdaQuery (head : Derivation c domain) (selected : Derivation _ family)
    {body : Section family} {arg : Section domain}
    (premise : NativeJudgement false (.term s domain) body) (operand : NativeJudgement false s arg)
    (compare : Decidable (premise.formation = selected)) :
    Inspection strategyRoots.moves (.apply selected (.lambda head premise.allowCuts) operand.allowCuts) := by
  cases compare with
  | isTrue same =>
    cases same
    exact ordinaryAnswer (.lambda head premise operand (MixedSubstitution.Code.factor (.term s domain) arg.member))
  | isFalse different =>
    refine .absent fun _ move => different ?_
    have keys := strategyOrdinaryFormation move
    change some (tag premise.allowCuts.formation) = some (tag selected) at keys
    exact (allowCuts_form premise).symm.trans (tag_injective (Option.some.inj keys))

/-- For the literal first projection of an actual native pair,
formation equality is necessary and sufficient for any strategy root. -/
def firstQuery (head : Derivation c domain) (tail : Derivation _ family)
    {left : Section domain} {right : Section (family.reindex left.member)}
    (lhs : NativeJudgement false s left) (rhs : NativeJudgement false s right)
    (compare : Decidable (lhs.formation = head)) :
    Inspection strategyRoots.moves (.first head (.pair tail lhs.allowCuts rhs.allowCuts)) := by
  cases compare with
  | isTrue same =>
    cases same
    exact ordinaryAnswer (.first tail lhs rhs)
  | isFalse different =>
    refine .absent fun _ move => different ?_
    have keys := strategyOrdinaryFormation move
    change some (tag lhs.allowCuts.formation) = some (tag head) at keys
    exact (allowCuts_form lhs).symm.trans (tag_injective (Option.some.inj keys))

/-- The second projection checks the actual dependent fibre at the
checked first member, transporting the native projected parameter by
the established Σ computation. -/
def secondQuery (tail : Derivation _ family)
    {left : Section domain} {right : Section (family.reindex left.member)}
    (lhs : NativeJudgement false s left) (rhs : NativeJudgement false s right)
    (compare : Decidable (rhs.formation = .pull tail left.member)) :
    Inspection strategyRoots.moves (.second tail (.pair tail lhs.allowCuts rhs.allowCuts)) := by
  cases compare with
  | isTrue same =>
    exact ordinaryAnswer (.second tail lhs rhs same)
  | isFalse different =>
    refine .absent fun _ move => different ?_
    have keys := strategyOrdinaryFormation move
    change some (tag rhs.allowCuts.formation) = some (tag (.pull tail (sigmaFirst (pairTerm left right)).member)) at keys
    have anchor := congrArg (fun member => tag (.pull tail member)) (sigma_beta_first left right)
    exact (allowCuts_form rhs).symm.trans (tag_injective ((Option.some.inj keys).trans anchor))

theorem first_root_iff (head : Derivation c domain) (tail : Derivation _ family)
    {left : Section domain} {right : Section (family.reindex left.member)}
    (lhs : NativeJudgement false s left) (rhs : NativeJudgement false s right) :
    (∃ next, strategyRoots.moves (.first head (.pair tail lhs.allowCuts rhs.allowCuts)) next) ↔ lhs.formation = head := by
  constructor
  · rintro ⟨_, move⟩
    have keys := strategyOrdinaryFormation move
    change some (tag lhs.allowCuts.formation) = some (tag head) at keys
    exact (allowCuts_form lhs).symm.trans (tag_injective (Option.some.inj keys))
  · intro same
    cases same
    have step := OrdinaryBeta.first tail lhs rhs
    let result := toAligned (roots := ordinaryPackedRoots) (.first lhs.formation (.pair tail lhs.allowCuts rhs.allowCuts))
      (pack lhs.allowCuts) step.preserves_inferredMember step
    exact ⟨result.val, .inl (.inl (.inl (.inr result.property)))⟩

private def natAnswer {A : Small c} {a : Section A}
    {first : NativeJudgement true s a} {next : NativeCutProof s} (step : LeafRoot (pack first) next) :
    Inspection strategyRoots.moves first :=
  let moved := toAligned (roots := leafRoots) first next step.full.preserves_inferredMember step
  .found ⟨moved.val, .inr moved.property⟩

/-- The original checked zero method supplies the formation for the
deterministic native branch leaf. -/
def zeroQuery {motive : Small (natural c).family.total} (form : Derivation _ motive)
    (methods : Methods motive) (checked : NativeJudgement true s methods.atZero) :
    Inspection strategyRoots.moves (eliminateProof form methods (zeroProof s)) :=
  natAnswer (.zero form methods checked.formation)

/-- The actual successor alternative builds the typed method cut from
the original double-binder formation. -/
def successorQuery {motive : Small (natural c).family.total} (form : Derivation _ motive)
    (methods : Methods motive) (predecessor : Read s)
    (checked : NativeJudgement true (stepScope s motive) methods.atStep) :
    Inspection strategyRoots.moves (eliminateProof form methods (successorProof s predecessor.value)) :=
  natAnswer (.successor form methods predecessor checked.formation)

/-- A computed Path redex always contracts by factoring the actual
signed evaluation map, with no search over dimensions or endpoints. -/
def computedPathQuery {ambient : DependentPaths.Ambient c} {value : Section ambient}
    (body : NativeJudgement false s.dimension value) (position : Map c DependentPaths.Interval) :
    Inspection strategyRoots.moves (computedPathRedex body position).proof :=
  let code := MixedSubstitution.Code.factor s.dimension (DependentPaths.siteMap position)
  let step := ComputedPathBeta.contract body position code
  let hit := toAligned (roots := computedPathPackedRoots) (computedPathRedex body position).proof (computedPathCut body code)
    step.preserves_inferredMember step
  .found ⟨hit.val, .inl (.inl (.inl (.inl hit.property)))⟩

/-- For a declared Path restriction, the checked abstraction body
gives the beta reduct even when a declared endpoint rule also applies. -/
def declaredPathQuery {ambient : DependentPaths.Ambient c} {value : Section ambient}
    {ends : DependentPaths.Endpoints ambient} (boundary : ∀ side, NativeJudgement false s (ends side))
    (body : NativeJudgement false s.dimension value) (fit : DependentPaths.BoundaryMatches value ends)
    (position : Map c DependentPaths.Interval) :
    Inspection strategyRoots.moves (declaredPathRedex boundary body fit position).proof :=
  let code := MixedSubstitution.Code.factor s.dimension (DependentPaths.siteMap position)
  let step := DeclaredPathRoot.beta boundary body fit position code
  let hit := toAligned (roots := declaredPathPackedRoots) (declaredPathRedex boundary body fit position).proof
    (computedPathCut body code) step.preserves_inferredMember step
  .found ⟨hit.val, .inl (.inl (.inr hit.property))⟩

/-- When the retained proof of the Glue base has the exact required
formation, the check uses the typed Glue beta rule directly. -/
def glueHit (formed : DependentGlue.Formation c) {whole : Section formed.input.base}
    {side : Section formed.input.part} (base : NativeJudgement false s whole)
    (part : NativeJudgement false (.face s formed.input.face) side)
    (valid : DependentGlue.Compatible formed.input whole side) (selected : base.formation = formed.base) :
    Inspection strategyRoots.moves (glueRedex formed base part valid).proof :=
  let step := GlueBeta.checked formed base part valid selected
  let hit := toAligned (roots := gluePackedRoots) (glueRedex formed base part valid).proof (pack base.allowCuts)
    step.preserves_inferredMember step
  .found ⟨hit.val, .inl (.inr (.inl hit.property))⟩

private def kanFaces {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {A : Small c} {a : Section A} :
    NativeJudgement true s a → Option (List (DependentKan.Exterior c))
  | .kan faces _ _ _ _ => some (List.ofFn faces)
  | _ => none

private theorem kan_root_has_full {first next : NativeCutProof s} {faces : List (DependentKan.Exterior c)}
    (head : kanFaces first.proof = some faces)
    (step : (((ComputedPathBeta first next ∨ OrdinaryBeta first next) ∨ DeclaredPathRoot first next) ∨
      (GlueBeta first next ∨ KanFullBeta first next)) ∨ LeafRoot first next) :
    ∃ wall ∈ faces, ∀ {d} (site : c.At d), wall.face.holds site := by
  rcases step with (((computed | ordinary) | declared) | (glue | kan)) | nat
  · cases computed; contradiction
  · cases ordinary <;> contradiction
  · cases declared <;> contradiction
  · cases glue <;> contradiction
  · cases kan with
    | @contract decls host ambient cap operands checked i full =>
      have allFaces : List.ofFn operands.faces = faces := Option.some.inj head
      subst faces
      exact ⟨operands.faces i, List.mem_ofFn.mpr ⟨i, rfl⟩, full⟩
  · cases nat <;> contradiction

open Russell.UATransport (intervalProduct)
open CutBoundary (FullWall KanOperands KanPremises)

variable {host : Host} {ambient : Lexical.TypeReading (intervalProduct c)}
  {cap : SurfaceReading s} {operands : KanOperands s}

private def fullAt (decide : ∀ i, Decidable (FullWall (operands.guards i))) (i : Fin operands.arity) :
    Option {i : Fin operands.arity // FullWall (operands.guards i)} :=
  match decide i with
  | .isTrue full => some ⟨i, full⟩
  | .isFalse _ => none

/-- Exhaust the literal ordered Kan table. A successful test emits
that checked full wall's actual upper mixed cut; complete failure
rules out every native principal root at this composition. -/
def kanQuery (decls : VariableDeclarations s) (checked : KanPremises host.lexical ambient cap operands)
    (decide : ∀ i, Decidable (FullWall (operands.guards i))) :
    Inspection strategyRoots.moves (ofReading checked.result).proof :=
  match found : (List.finRange operands.arity).findSome? (fullAt decide) with
  | some winner =>
    let step := KanFullBeta.contract decls (host := host) checked winner.val winner.property
    let hit := toAligned (roots := kanFullPackedRoots) (ofReading checked.result).proof
      (fullKanCut decls (host := host) checked winner.val winner.property) step.preserves_inferredMember step
    .found ⟨hit.val, .inl (.inr (.inr hit.property))⟩
  | none => .absent fun _ move => by
    obtain ⟨wall, listed, full⟩ := kan_root_has_full (first := pack (ofReading checked.result).proof)
      (faces := List.ofFn operands.faces) rfl move
    obtain ⟨index, rfl⟩ := List.mem_ofFn.mp listed
    have rejected := (List.findSome?_eq_none_iff.mp found) index (List.mem_finRange index)
    change fullAt decide index = none at rejected
    have possible : fullAt decide index ≠ none := by
      unfold fullAt
      cases decide index with
      | isTrue => intro impossible; contradiction
      | isFalse failed => exact (failed full).elim
    exact possible rejected

/-- Finite generators turn the actual stability law of each face
into a computable fullness test on its finite generalized sites. -/
def finiteKanQuery (decls : VariableDeclarations s) (checked : KanPremises host.lexical ambient cap operands)
    (generators : FiniteGenerators c) : Inspection strategyRoots.moves (ofReading checked.result).proof :=
  kanQuery decls checked (fun i =>
    decidable_of_iff (generators.fullTest (operands.faces i) = true) (generators.fullTest_exact (operands.faces i)))

namespace OpaqueFormation

private abbrev terminal := PresheafNat.terminal

private abbrev propositions : Presheaf.{0} where
  At _ := Prop
  restrict prop _ := prop
  identity _ := rfl
  compose _ _ _ := rfl
  congruent := by intros; rfl

private def propositionMap (prop : Prop) : Map terminal propositions :=
  ⟨fun _ => prop, fun _ _ => rfl⟩

private theorem pulledType (prop : Prop) : (natural propositions).reindex (propositionMap prop) = natural terminal :=
  (Fibrant.reindex_compose PresheafNat.fibrantNat (terminalMap propositions) (propositionMap prop)).trans
    (congrArg PresheafNat.fibrantNat.reindex (Map.equal_of_apply_eq fun _ => rfl))

private def propositionFormation (prop : Prop) : Derivation terminal (natural terminal) :=
  pulledType prop ▸ Derivation.pull (.given (natural propositions)) (propositionMap prop)

private def pullTag {base : Presheaf.{0}} {type : Small base} :
    Derivation base type → Option (Σ context : Presheaf.{0}, Map base context)
  | .pull _ map => some ⟨_, map⟩
  | _ => none

private theorem pullTag_transport {base : Presheaf.{0}} {A B : Small base} (same : A = B)
    (form : Derivation base A) :
    pullTag (same ▸ form : Derivation base B) = pullTag form := by
  cases same
  rfl

private theorem propositionFormation_iff (p q : Prop) :
    propositionFormation p = propositionFormation q ↔ (p ↔ q) := by
  constructor
  · intro forms
    have left : pullTag (propositionFormation p) = some ⟨propositions, propositionMap p⟩ :=
      pullTag_transport (pulledType p) (.pull (.given (natural propositions)) (propositionMap p))
    have right : pullTag (propositionFormation q) = some ⟨propositions, propositionMap q⟩ :=
      pullTag_transport (pulledType q) (.pull (.given (natural propositions)) (propositionMap q))
    have keys := left.symm.trans ((congrArg pullTag forms).trans right)
    have maps : propositionMap p = propositionMap q := eq_of_heq (Sigma.mk.inj (Option.some.inj keys)).2
    have equal : p = q := congrArg (fun (map : Map terminal propositions) => map.apply (d := 0) ()) maps
    exact Iff.of_eq equal
  · intro same
    exact congrArg propositionFormation (propext same)

private def closedScope : Telescope terminal 0 := .empty terminal

private abbrev body := natural (natural terminal).family.total

private def right : Section (body.reindex (zero (c := terminal)).member) :=
  ⟨⟨fun site => ⟨site, (0 : Nat)⟩, fun _ _ => rfl⟩, fun _ => rfl⟩

private def leftProof (p : Prop) : NativeJudgement false closedScope (zero (c := terminal)) :=
  .supplied (propositionFormation p) zero

private def rightProof : NativeJudgement false closedScope right :=
  .supplied (.pull (naturalForm (natural terminal).family.total) zero.member) right

/-- A total exact query on unrestricted native semantic proofs would
decide every Lean proposition. The first projection sees an arbitrary
semantic map retained in one literal formation, even though the typed
pair and both compared displayed Nat types are fixed. -/
def principal_decides_propositions (query : PrincipalQuery) (p : Prop) : Decidable p := by
  let tail := naturalForm (natural terminal).family.total
  let source : NativeJudgement true closedScope (sigmaFirst (pairTerm (zero (c := terminal)) right)) :=
    .first (propositionFormation True) (.pair tail (leftProof p).allowCuts rightProof.allowCuts)
  have criteria : (∃ next, strategyRoots.moves source next) ↔ (p ↔ True) :=
    (first_root_iff (propositionFormation True) tail (leftProof p) rightProof).trans (propositionFormation_iff p True)
  match query source rfl with
  | .found ⟨next, move⟩ => exact .isTrue ((criteria.mp ⟨next, move⟩).mpr True.intro)
  | .absent denied =>
    exact .isFalse fun yes => by
      obtain ⟨next, move⟩ := criteria.mpr ⟨fun _ => True.intro, fun _ => yes⟩
      exact denied next move

end OpaqueFormation

end PrincipalHeadDecision
end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.NativeCutProof.NatNormalization
