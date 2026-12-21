import CubicalLexicalDirectSelectedGuardedKanPeaks
import CubicalLexicalDirectSelectedAscriptionConfluence

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open CutBoundary (FullWall fullWallTarget upperWallCut)
open FormationCompiler (Derivation)
open Lexical (SubstitutionContext)
open ScheduledRussellProducts (Small)
open SimpleFunctions (ReductionJoin ReductionPath)

variable {context : Presheaf.{0}} {scope : Telescope context n} {decls : VariableDeclarations scope}
variable {host : Host}

private def leadingPulls : {c : Presheaf.{0}} → {type : Small c} → Derivation c type → Nat
  | _, _, .pull prior _ => leadingPulls prior + 1
  | _, _, _ => 0

private theorem cutAddsPull {ctx : SubstitutionContext} {body : CutSource ctx.source ctx.sourceDecls}
    {read : SurfaceReading ctx.target} (checked : Derives host (.cut ctx body) read) :
    ∃ prior, Derives host body prior ∧ leadingPulls read.formation = leadingPulls prior.formation + 1 := by
  have computed := checked.accepts
  simp only [eliminate, Option.map_eq_some_iff] at computed
  obtain ⟨prior, bodyAt, rfl⟩ := computed
  exact ⟨prior, eliminate_reflects host body prior bodyAt,
    congrArg (fun result : InferredMember ctx.new => leadingPulls result.formation) (prior.pull_reading ctx.target ctx.geometry.map)⟩

private theorem ascriptionPulls {written : Expr .formation n scope.dimensionCount} {body : CutSource scope decls}
    {formed : Lexical.TypeReading context} (formation : Forms host scope decls written formed)
    {read : SurfaceReading scope} (checked : Derives host (.ascribeBuilt written body) read) :
    leadingPulls read.formation = leadingPulls formed.expected.form := by
  obtain ⟨_, selected, operand, offered⟩ := Derives.ascribed_operand formation checked
  have agrees := congrArg SurfaceReading.inferredMember (sameReading checked (.ascribeBuilt formation operand offered))
  exact congrArg (fun result : InferredMember context => leadingPulls result.formation) (agrees.trans selected.literalReading)

private theorem identityTarget {written : Expr .formation n scope.dimensionCount} {body target : CutSource scope decls}
    (erase : IdentityAscriptionRoot host (.ascribeBuilt written body) target) : target = body := by
  cases erase
  rfl

section Wall

variable {arity : Nat} {family : Expr .formation n (scope.dimensionCount + 1)}
variable {cap : CutSource scope decls} {guards : Fin arity → WrittenFace scope}
variable {walls : ∀ i, WallSource (decls := decls) guards i}
variable {head : CheckedKanHead host family cap guards walls}

/-- Erasure of the upper annotation would identify the actual nested
cut formation with the single upper pull. Their leading pull depths
differ, even when the two checked sections are carried by equal types. -/
theorem KanRootCertificate.no_upper_identity {index : Fin arity} {codes : KanAnnotations scope}
    (cert : KanRootCertificate head index codes) {target : CutSource scope decls}
    (erase : IdentityAscriptionRoot host cert.target target) : False := by
  let ctx := upperWallCut decls (guards index) cert.full
  let child := CutSource.cut ctx (.ascribeBuilt codes.wall (walls index))
  change IdentityAscriptionRoot host (.ascribeBuilt codes.upper child) target at erase
  have shape : target = child := identityTarget erase
  subst target
  obtain ⟨computed⟩ := cert.principal.exact
  have upperAt : Derives host (.ascribeBuilt codes.upper child) computed.after := computed.targetAt
  obtain ⟨_, _, cutAt, _⟩ := Derives.ascribed_operand cert.upperAt.accepts upperAt
  obtain ⟨_, wallAt, cutDepth⟩ := cutAddsPull cutAt
  have wallDepth := ascriptionPulls cert.wallAt.accepts wallAt
  have upperDepth := ascriptionPulls cert.upperAt.accepts upperAt
  obtain ⟨deletion⟩ := erase.exact
  have equal :=
    (congrArg SurfaceReading.inferredMember (sameReading upperAt deletion.sourceAt)).trans
      (deletion.reads.trans (congrArg SurfaceReading.inferredMember (sameReading deletion.targetAt cutAt)))
  have depths := congrArg (fun observed : InferredMember context => leadingPulls observed.formation) equal
  have impossible := upperDepth.symm.trans (depths.trans (cutDepth.trans (congrArg (· + 1) wallDepth)))
  change leadingPulls head.ambient.expected.form + 1 = leadingPulls head.ambient.expected.form + 2 at impossible
  omega

end Wall

inductive WrittenIdentityView (written : Expr .formation n scope.dimensionCount)
    (body : CutSource scope decls) : CutSource scope decls → Prop
  | erase (identity : IdentityAscriptionRoot host (.ascribeBuilt written body) body) :
      WrittenIdentityView written body body
  | inside {moved : CutSource scope decls} (path : ContextStep (identityAscriptionRules host) body moved) :
      WrittenIdentityView written body (.ascribeBuilt written moved)

theorem writtenIdentity_view {written : Expr .formation n scope.dimensionCount} {body target : CutSource scope decls}
    (move : ContextStep (identityAscriptionRules host) (.ascribeBuilt written body) target) :
    WrittenIdentityView (host := host) written body target := by
  cases move with
  | root root =>
    rcases root with typed | code
    · cases typed with
      | erase formed accepted chosen => exact .erase (.erase formed accepted chosen)
    · cases code
  | ascribeBuilt _ operand => exact .inside operand

section Wall

variable {arity : Nat} {family : Expr .formation n (scope.dimensionCount + 1)}
variable {cap : CutSource scope decls} {guards : Fin arity → WrittenFace scope}
variable {walls : ∀ i, WallSource (decls := decls) guards i}
variable {head : CheckedKanHead host family cap guards walls}

theorem noIdentityCut {ctx : SubstitutionContext} {body : CutSource ctx.source ctx.sourceDecls}
    {target : CutSource ctx.target ctx.targetDecls} (step : (identityAscriptionRules host).moves (.cut ctx body) target) :
    False := by
  rcases step with type | code
  · cases type
  · cases code

/-- In an actual full-wall reduct, an identity step either removes
the checked wall annotation or takes place inside the whole wall.
The upper annotation and cut themselves admit no identity root. -/
theorem KanRootCertificate.identity_residual_view {index : Fin arity} {codes : KanAnnotations scope}
    (cert : KanRootCertificate head index codes) {target : CutSource scope decls}
    (step : ContextStep (identityAscriptionRules host) cert.target target) :
    (IdentityAscriptionRoot host (.ascribeBuilt codes.wall (walls index)) (walls index) ∧
      target = .ascribeBuilt codes.upper (.cut (upperWallCut decls (guards index) cert.full) (walls index))) ∨
    (∃ changed, ContextStep (identityAscriptionRules host) (walls index) changed ∧
      target = fullWallTarget (guards index) cert.full changed codes.wall codes.upper) := by
  let ctx := upperWallCut decls (guards index) cert.full
  change ContextStep (identityAscriptionRules host)
    (.ascribeBuilt codes.upper (.cut ctx (.ascribeBuilt codes.wall (walls index)))) target at step
  cases writtenIdentity_view step with
  | erase upper => exact (cert.no_upper_identity upper).elim
  | inside child =>
    rcases child.cut_view with atCut | ⟨_, inside, rfl⟩
    · exact (noIdentityCut atCut).elim
    · cases writtenIdentity_view inside with
      | erase wall => exact .inl ⟨wall, rfl⟩
      | inside operand => exact .inr ⟨_, operand, rfl⟩

end Wall

/-- Keep exactly the old mixed peak. The new direction runs from the
label-merged residual to the result of the actual identity step. -/
inductive ResidualErasureSlide (walls : RootRelation) (host : Host) :
    {c : Presheaf.{0}} → {k : Nat} → {s : Telescope c k} → {ds : VariableDeclarations s} →
      CutSource s ds → CutSource s ds → Prop
  | follow {c : Presheaf.{0}} {k : Nat} {s : Telescope c k} {ds : VariableDeclarations s}
      {original merged erased : CutSource s ds}
      (merge : FullWallResidualMerge walls original merged)
      (identity : ContextStep (identityAscriptionRules host) original erased) :
      ResidualErasureSlide walls host merged erased

theorem ResidualErasureSlide.decreases {walls : RootRelation} {first next : CutSource scope decls}
    (step : ResidualErasureSlide walls host first next) : next.reductionWeight < first.reductionWeight := by
  cases step with
  | follow merge identity =>
    have same := congrArg List.length merge.word
    rw [preorderWord_length, preorderWord_length] at same
    exact same.symm ▸ identity.decreases (identityAscriptionRules_decreases host)

namespace GuardedKanProfile

variable (profile : GuardedKanProfile host) (least : AscriptionGoalTests host)

def erasureSlideRules : RootRelation := ⟨ResidualErasureSlide (profile.canonicalRoot least) host⟩

def selectedWithErasureSlides : RootRelation :=
  ⟨fun first next => (profile.selectedWithIdentityAscriptions least).moves first next ∨
    (profile.erasureSlideRules least).moves first next⟩

/-- The witnessed shortcut is a literal old zigzag. In particular,
no equality between different raw wall readings is added. -/
theorem erasureSlide_expands {first next : CutSource scope decls}
    (step : (profile.erasureSlideRules least).moves first next) :
    SourceConversion (profile.selectedWithIdentityAscriptions least) first next := by
  cases step with
  | follow merge identity =>
    have back : SourceConversion (profile.selectedWithIdentityAscriptions least) _ _ :=
      .single (.inr (.root (.inl (.inr merge))))
    exact back.trans (.single (.inl
      (identity.weakenRoots (nextRule := profile.selectedWithIdentityAscriptions least) Or.inr)))

theorem selectedWithErasureSlides_conversion_iff (first next : CutSource scope decls) :
    SourceConversion (profile.selectedWithErasureSlides least) first next ↔
    SourceConversion (profile.selectedWithIdentityAscriptions least) first next := by
  constructor
  · intro path
    apply path.convert_via_roots
    intro _ _ _ _ _ _ root
    exact root.elim (fun old => .single (.inl (.root old))) (profile.erasureSlide_expands least)
  · exact SourceConversion.convert_via_roots (rule := profile.selectedWithIdentityAscriptions least)
      (targetRule := profile.selectedWithErasureSlides least) (fun root => .single (.inl (.root (.inl root))))

theorem selectedWithErasureSlides_sound : RootSound (profile.selectedWithErasureSlides least) host := by
  intro _ _ _ _ first next move
  have witnessed : SourceConversion (profile.selectedWithErasureSlides least) first next := .single (.inl (.root move))
  exact ((profile.selectedWithErasureSlides_conversion_iff least first next).mp witnessed).toEquality
    (profile.selectedIdentityReplayRules least).sound

/-- The single new root kind strictly decreases constructor weight,
so the existing annotation and primitive-label counters still suffice. -/
theorem selectedWithErasureSlides_stronglyNormalizing :
    WellFounded (fun next first : CutSource scope decls =>
      ContextStep (profile.selectedWithErasureSlides least) first next) := by
  apply Subrelation.wf _
    (InvImage.wf fullWallResidualRank (Prod.lex Nat.lt_wfRel (Prod.lex Nat.lt_wfRel Nat.lt_wfRel)).wf)
  intro next first step
  rcases ContextStep.splitRootUnion (left := profile.selectedWithIdentityAscriptions least)
    (right := profile.erasureSlideRules least) step with kept | slide
  · rcases ContextStep.splitRootUnion (left := profile.selectedWithResidualMerges least)
      (right := identityAscriptionRules host) kept with old | identity
    · exact profile.residualMerges_rank least (old.weakenRoots (profile.selected_in_full least))
    · exact Prod.Lex.left _ _ (identity.decreases (identityAscriptionRules_decreases host))
  · exact Prod.Lex.left _ _ (slide.decreases (fun edge => ResidualErasureSlide.decreases edge))

/-- The actual merge and any compatible type or code identity
erasure on its source now have a literal directed join. The other
wall need not permit an erasure. -/
theorem residualMerge_identityPeak {source merged erased : CutSource scope decls}
    (merge : FullWallResidualMerge (profile.canonicalRoot least) source merged)
    (identity : ContextStep (identityAscriptionRules host) source erased) :
    ReductionJoin (ContextStep (profile.selectedWithErasureSlides least)) merged erased :=
  ⟨erased, .single (.root (.inr (.follow merge identity))), .refl _⟩

end GuardedKanProfile

private theorem identityRoot_target_unique {first left right : CutSource scope decls}
    (one : (identityAscriptionRules host).moves first left) (two : (identityAscriptionRules host).moves first right) :
    left = right := by
  rcases one with type | code <;> rcases two with nextType | nextCode
  · cases type; cases nextType; rfl
  · cases type; cases nextCode
  · cases code; cases nextType
  · cases code; cases nextCode; rfl

private def chooseActualIdentity (checks : KanRootTests host) :
    (source : CutSource scope decls) → Option {target : CutSource scope decls // (identityAscriptionRules host).moves source target}
  | .ascribeBuilt written body =>
    (checkTypeIdentity checks written body).map fun found => ⟨found.val, .inl found.property⟩
  | .ascribeBuiltCode written body =>
    (checkCodeIdentity checks written body).map fun found => ⟨found.val, .inr found.property⟩
  | _ => none

private def actualIdentitySelector (checks : KanRootTests host) : RootSelector (identityAscriptionRules host) where
  next := chooseActualIdentity checks
  exhausted _ missing _ move := by
    rcases move with type | code
    · cases type with
      | erase formed checked query =>
        have denied := Option.map_eq_none_iff.mp missing
        have present := checkTypeIdentity_present checks (.erase formed checked query)
        rw [denied] at present
        cases present
    · cases code with
      | erase formed checked query =>
        have denied := Option.map_eq_none_iff.mp missing
        have present := checkCodeIdentity_present checks (.erase formed checked query)
        rw [denied] at present
        cases present

/-- A finite record offers the preceding real merge. It supplies no
identity-erasure evidence: the actual host checks are run at all
compatible positions of that original residual. -/
structure RecordedMergeOrigin (walls : RootRelation) (current : CutSource scope decls) where
  original : CutSource scope decls
  merge : FullWallResidualMerge walls original current

abbrev ErasureSlideCatalogue (walls : RootRelation) :=
  ∀ {c : Presheaf.{0}} {k : Nat} {s : Telescope c k} {ds : VariableDeclarations s}
    (current : CutSource s ds), List (RecordedMergeOrigin walls current)

namespace ErasureSlideCatalogue

variable {walls : RootRelation} (records : ErasureSlideCatalogue walls)

def rules (host : Host) : RootRelation :=
  ⟨fun first next => ∃ origin ∈ records first, ContextStep (identityAscriptionRules host) origin.original next⟩

theorem checked {first next : CutSource scope decls} (move : (records.rules host).moves first next) :
    ResidualErasureSlide walls host first next := by
  obtain ⟨origin, _, erase⟩ := move
  exact .follow origin.merge erase

end ErasureSlideCatalogue

def identityAscriptionEnumerator (checks : KanRootTests host) : FiniteRootEnumerator (identityAscriptionRules host) :=
  FiniteRootEnumerator.ofUnique (actualIdentitySelector checks) identityRoot_target_unique

namespace ErasureSlideCatalogue

variable {walls : RootRelation} (records : ErasureSlideCatalogue walls)

def enumerator (checks : KanRootTests host) : FiniteRootEnumerator (records.rules host) where
  roots current :=
    (records current).attach.flatMap fun origin =>
      ((identityAscriptionEnumerator checks).children origin.val.original).map
        fun candidate => ⟨candidate.val, ⟨origin.val, origin.property, candidate.property⟩⟩
  complete move := by
    obtain ⟨origin, listed, erase⟩ := move
    let checker := identityAscriptionEnumerator checks
    obtain ⟨erased, found, exactTarget⟩ := (checker.children_exact _ _).mpr erase
    refine ⟨⟨erased.val, ⟨origin, listed, erased.property⟩⟩, ?_, exactTarget⟩
    apply List.mem_flatMap.mpr
    exact ⟨⟨origin, listed⟩, List.mem_attach _ _, List.mem_map.mpr ⟨erased, found, rfl⟩⟩

end ErasureSlideCatalogue

namespace GuardedKanProfile

variable (profile : GuardedKanProfile host) (least : AscriptionGoalTests host)
variable (records : ErasureSlideCatalogue (profile.canonicalRoot least))

def selectedWithRecordedErasureSlides : RootRelation :=
  ⟨fun first next => (profile.selectedWithIdentityAscriptions least).moves first next ∨ (records.rules host).moves first next⟩

theorem selectedWithRecordedErasureSlides_conversion_iff (first next : CutSource scope decls) :
    SourceConversion (profile.selectedWithRecordedErasureSlides least records) first next ↔
    SourceConversion (profile.selectedWithIdentityAscriptions least) first next := by
  constructor
  · intro path
    apply path.convert_via_roots
    intro _ _ _ _ _ _ root
    rcases root with old | witnessed
    · exact .single (.inl (.root old))
    · exact profile.erasureSlide_expands least (records.checked witnessed)
  · exact SourceConversion.convert_via_roots (rule := profile.selectedWithIdentityAscriptions least)
      (targetRule := profile.selectedWithRecordedErasureSlides least records) (fun edge => .single (.inl (.root (.inl edge))))

theorem selectedWithRecordedErasureSlides_stronglyNormalizing :
    WellFounded (fun next first : CutSource scope decls =>
      ContextStep (profile.selectedWithRecordedErasureSlides least records) first next) :=
  Subrelation.wf
    (fun step => step.weakenRoots (firstRule := profile.selectedWithRecordedErasureSlides least records)
      (nextRule := profile.selectedWithErasureSlides least) (fun root => root.imp id records.checked))
    (profile.selectedWithErasureSlides_stronglyNormalizing least)

/-- Listing the actual merge origin suffices for the finite phase
to contain the directed mixed join. The identity proof is found by
the enumerator rather than stored in that origin. -/
theorem recordedResidualIdentityPeak {merged erased : CutSource scope decls}
    {origin : RecordedMergeOrigin (profile.canonicalRoot least) merged}
    (listed : origin ∈ records merged) (erase : ContextStep (identityAscriptionRules host) origin.original erased) :
    ReductionJoin (ContextStep (profile.selectedWithRecordedErasureSlides least records)) merged erased :=
  ⟨erased, .single (.root (.inr ⟨origin, listed, erase⟩)), .refl _⟩

/-- Given the previous finite enumerator, run its actual compatible
steps together with the freshly checked one-step identity slides. -/
def normalizeRecordedErasureSlides (before : FiniteRootEnumerator (profile.selectedWithIdentityAscriptions least))
    (source : CutSource scope decls) : FinishedReduction (profile.selectedWithRecordedErasureSlides least records) source :=
  let enumerator := before.union (records.enumerator profile.tests)
  (profile.selectedWithRecordedErasureSlides_stronglyNormalizing least records).fix
    (C := fun term => FinishedReduction (profile.selectedWithRecordedErasureSlides least records) term)
    (fun term descend =>
      match found : enumerator.children term with
      | [] => ⟨term, .refl _, (enumerator.empty_children_iff term).mp (List.isEmpty_iff.mpr found)⟩
      | child :: _ =>
        let rest := descend child.val child.property
        ⟨rest.normal, .more child.property rest.path, rest.terminal⟩) source

theorem normalizeRecordedErasureSlides_observe
    (before : FiniteRootEnumerator (profile.selectedWithIdentityAscriptions least)) (source : CutSource scope decls) :
    observe host (profile.normalizeRecordedErasureSlides least records before source).normal = observe host source := by
  let finish := profile.normalizeRecordedErasureSlides least records before source
  have equality : SourceConversion (profile.selectedWithRecordedErasureSlides least records) source finish.normal :=
    finish.path.lift id (fun step => .single (.inl step))
  exact (((profile.selectedWithRecordedErasureSlides_conversion_iff least records _ _).mp equality).toEquality
    (profile.selectedIdentityReplayRules least).sound).observe_eq.symm

theorem normalizeRecordedErasureSlides_recheck
    (before : FiniteRootEnumerator (profile.selectedWithIdentityAscriptions least)) {source : CutSource scope decls}
    {reading : SurfaceReading scope} (accepted : Derives host source reading) :
    ∃ result, Derives host (profile.normalizeRecordedErasureSlides least records before source).normal result ∧
      reading.inferredMember = result.inferredMember := by
  let finish := profile.normalizeRecordedErasureSlides least records before source
  have equality : SourceConversion (profile.selectedWithRecordedErasureSlides least records) source finish.normal :=
    finish.path.lift id (fun step => .single (.inl step))
  exact (((profile.selectedWithRecordedErasureSlides_conversion_iff least records _ _).mp equality).toEquality
    (profile.selectedIdentityReplayRules least).sound).transport accepted

end GuardedKanProfile

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource
