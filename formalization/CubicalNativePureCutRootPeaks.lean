import CubicalNativePureCutConfluence

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.NativeJudgement

open LexicalRussell.Direct.CutSource (NativeCutProof)
open LexicalRussell.Direct.CutSource.NativeCutProof (literalNativeUnitalCutPackedRoots LiteralNativeUnitalCut PureNativeUnitalCut
  Compatible pureCut_triple_head_peak pureCut_inner_unit_peak pureCut_outer_unit_peak pureCut_erase_vs_payload pureCut_fuse_vs_payload)
open SimpleFunctions (ReductionPath ReductionJoin)

variable {c : Presheaf.{0}} {n : Nat} {s : Telescope c n}

structure BareCut (c : Presheaf.{0}) where
  old : Presheaf.{0}
  count : Nat
  source : Telescope old count
  map : Map c old
  code : MixedSubstitution.Code c source map
  body : NativeCutProof source

def BareCut.pack (cut : BareCut c) (target : Telescope c n) : NativeCutProof target :=
  cut.body.underSubstitution target cut.code

def cutView (input : NativeCutProof s) : Option (BareCut c) := by
  cases input with
  | mk type member proof =>
    cases proof
    case substitute _member _enabled body _map code => exact some ⟨_, _, _, _, code, ⟨_, _, body⟩⟩
    all_goals exact none

theorem cutView_pack (cut : BareCut c) (target : Telescope c n) : cutView (cut.pack target) = some cut := by
  cases cut with
  | mk old count source map code body => cases body <;> rfl

theorem cutView_injective {first next : BareCut c} (same : first.pack s = next.pack s) : first = next := by
  exact Option.some.inj ((cutView_pack first s).symm.trans ((congrArg cutView same).trans (cutView_pack next s)))

def BareCut.under (cut : BareCut c) (after : NativeCutProof cut.source) : BareCut c := { cut with body := after }

def BareCut.underCase (cut : BareCut c) (roots : RootRelation) (next : NativeCutProof s) : Prop :=
  ∃ advanced : NativeCutProof cut.source, Compatible roots cut.body advanced ∧ next = (cut.under advanced).pack s

/-- The exact packed image of a typed native root step. -/
def PackedRootStep (roots : RootRelation) (first next : NativeCutProof s) : Prop :=
  ∃ atProof : NativeJudgement true s first.member,
    next = ⟨first.type, first.member, atProof⟩ ∧ roots.moves first.proof atProof

/-- A compatible step on a bare cut is a root step or moves the
actual typed body, keeping precisely the original cut frame. -/
theorem compatible_from_cut_frame {roots : RootRelation} (cut : BareCut c) {first next : NativeCutProof s}
    (step : Compatible roots first next) (same : cut.pack s = first) :
    PackedRootStep roots (cut.pack s) next ∨ cut.underCase roots next := by
  cases step with
  | atProof moved =>
    cases moved
    case root root => exact Or.inl (same.symm ▸ ⟨_, rfl, root⟩)
    case underCut left right move map code =>
      let original : BareCut c := ⟨_, _, _, map, code, ⟨_, _, left⟩⟩
      have matchCut : cut = original := cutView_injective (s := s) same
      subst cut
      exact Or.inr ⟨⟨_, _, right⟩, .atProof move, rfl⟩
    all_goals
      have impossible := (cutView_pack cut s).symm.trans (congrArg cutView same)
      cases impossible

private theorem pureCutStep_from_frame (cut : BareCut c) {first next : NativeCutProof s}
    (step : PureNativeUnitalCut first next) (same : cut.pack s = first) :
    LiteralNativeUnitalCut (cut.pack s) next ∨ cut.underCase literalNativeUnitalCutPackedRoots.align next := by
  rcases compatible_from_cut_frame cut step same with ⟨_, rfl, root⟩ | payload
  · exact .inl root
  · exact .inr payload

def bareCut {old : Presheaf.{0}} {m : Nat} {source : Telescope old m} (body : NativeCutProof source)
    {map : Map c old} (code : MixedSubstitution.Code c source map) : BareCut c := ⟨_, _, _, _, code, body⟩

private theorem erase_versus_literal (body : NativeCutProof s)
    (unit : MixedSubstitution.Code c s (Map.identityMap c)) {first right : NativeCutProof s}
    (step : LiteralNativeUnitalCut first right) (same : (bareCut body unit).pack s = first) :
    ReductionJoin PureNativeUnitalCut body right := by
  cases step with
  | eraseIdentity other code =>
    have cuts : bareCut body unit = bareCut right code := cutView_injective same
    obtain ⟨_, _, _, _, _, bodies⟩ := BareCut.mk.inj cuts
    cases eq_of_heq bodies
    exact ReductionJoin.refl _ _
  | fuse intermediate payload first next =>
    have cuts : bareCut body unit = bareCut (payload.underSubstitution intermediate first) next := cutView_injective same
    obtain ⟨oldEq, countEq, sourceEq, mapEq, codeEq, bodyEq⟩ := BareCut.mk.inj cuts
    cases oldEq
    cases countEq
    cases sourceEq
    cases mapEq
    cases codeEq
    cases bodyEq
    exact (pureCut_outer_unit_peak payload first unit).2.2.symm ▸ ReductionJoin.refl _ _

private theorem erase_versus_compatible (body : NativeCutProof s)
    (unit : MixedSubstitution.Code c s (Map.identityMap c)) {first right : NativeCutProof s}
    (step : PureNativeUnitalCut first right) (same : (bareCut body unit).pack s = first) :
    ReductionJoin PureNativeUnitalCut body right := by
  rcases pureCutStep_from_frame (bareCut body unit) step same with root | ⟨advanced, changes, rfl⟩
  · exact erase_versus_literal body unit root rfl
  · exact (pureCut_erase_vs_payload changes unit).2.2

private def fusedView (input : NativeCutProof s) : Option (NativeCutProof s) := do
  let outer ← cutView input
  let inner ← cutView outer.body
  some (inner.body.underSubstitution s (inner.code.precompose outer.map))

private theorem fusedView_double {old middle : Presheaf.{0}} {m k : Nat}
    {source : Telescope old m} (intermediate : Telescope middle k) (body : NativeCutProof source)
    {first : Map middle old} {next : Map c middle}
    (inner : MixedSubstitution.Code middle source first) (outer : MixedSubstitution.Code c intermediate next) :
    fusedView ((body.underSubstitution intermediate inner).underSubstitution s outer) =
      some (body.underSubstitution s (inner.precompose next)) := by
  cases body <;> rfl

private theorem fuse_versus_literal {old middle : Presheaf.{0}} {m k : Nat}
    {source : Telescope old m} (intermediate : Telescope middle k) (body : NativeCutProof source)
    {firstMap : Map middle old} {nextMap : Map c middle}
    (first : MixedSubstitution.Code middle source firstMap) (next : MixedSubstitution.Code c intermediate nextMap)
    {initial right : NativeCutProof s} (step : LiteralNativeUnitalCut initial right)
    (same : (body.underSubstitution intermediate first).underSubstitution s next = initial) :
    ReductionJoin PureNativeUnitalCut (body.underSubstitution s (first.precompose nextMap)) right := by
  cases step with
  | eraseIdentity other unit =>
    exact (erase_versus_literal right unit (LiteralNativeUnitalCut.fuse intermediate body first next) same.symm).symm
  | fuse other payload inner outer =>
    have outputs := congrArg fusedView same
    rw [fusedView_double, fusedView_double] at outputs
    rw [Option.some.inj outputs]
    exact ReductionJoin.refl _ _

private theorem inner_literal_versus_fuse {old middle : Presheaf.{0}} {m k : Nat}
    {source : Telescope old m} (intermediate : Telescope middle k) (body : NativeCutProof source)
    {firstMap : Map middle old} {nextMap : Map c middle}
    (first : MixedSubstitution.Code middle source firstMap) (next : MixedSubstitution.Code c intermediate nextMap)
    {initial after : NativeCutProof intermediate} (step : LiteralNativeUnitalCut initial after)
    (same : (bareCut body first).pack intermediate = initial) :
    ReductionJoin PureNativeUnitalCut (body.underSubstitution s (first.precompose nextMap)) (after.underSubstitution s next) := by
  cases step with
  | eraseIdentity other unit =>
    have cuts : bareCut body first = bareCut after unit := cutView_injective same
    obtain ⟨oldEq, countEq, sourceEq, mapEq, codeEq, bodyEq⟩ := BareCut.mk.inj cuts
    cases oldEq
    cases countEq
    cases sourceEq
    cases mapEq
    cases codeEq
    cases bodyEq
    exact (pureCut_inner_unit_peak body unit next).2.2.symm ▸ ReductionJoin.refl _ _
  | fuse other payload inner outer =>
    have cuts : bareCut body first = bareCut (payload.underSubstitution other inner) outer := cutView_injective same
    obtain ⟨oldEq, countEq, sourceEq, mapEq, codeEq, bodyEq⟩ := BareCut.mk.inj cuts
    cases oldEq
    cases countEq
    cases sourceEq
    cases mapEq
    cases codeEq
    cases bodyEq
    exact (pureCut_triple_head_peak payload inner first next).2.2.symm

private theorem fuse_versus_compatible {old middle : Presheaf.{0}} {m k : Nat}
    {source : Telescope old m} (intermediate : Telescope middle k) (body : NativeCutProof source)
    {firstMap : Map middle old} {nextMap : Map c middle}
    (first : MixedSubstitution.Code middle source firstMap) (next : MixedSubstitution.Code c intermediate nextMap)
    {initial right : NativeCutProof s} (step : PureNativeUnitalCut initial right)
    (same : (body.underSubstitution intermediate first).underSubstitution s next = initial) :
    ReductionJoin PureNativeUnitalCut (body.underSubstitution s (first.precompose nextMap)) right := by
  rcases pureCutStep_from_frame (bareCut (body.underSubstitution intermediate first) next) step same with root | ⟨advanced, under, rfl⟩
  · exact fuse_versus_literal intermediate body first next root rfl
  · rcases pureCutStep_from_frame (bareCut body first) under rfl with innerRoot | ⟨deeper, moves, rfl⟩
    · exact inner_literal_versus_fuse intermediate body first next innerRoot rfl
    · exact (pureCut_fuse_vs_payload moves first next).2.2

/-- Every literal unit erasure or cut fusion joins its exact contextual
competitor, including one below either of the composed cut frames. -/
theorem pureNativeUnitalCut_rootPeaks : PureCutRootPeaks := by
  intro c n scope initial left right root competing
  cases root with
  | eraseIdentity body unit => exact erase_versus_compatible left unit competing rfl
  | fuse intermediate body first next => exact fuse_versus_compatible intermediate body first next competing rfl

/-- Pure native unit erasure and cut fusion are confluent on literal
proofs in every native compatible context. -/
theorem pureNativeUnitalCut_confluent {initial left right : NativeCutProof s}
    (toLeft : ReductionPath PureNativeUnitalCut initial left)
    (toRight : ReductionPath PureNativeUnitalCut initial right) :
    ReductionJoin PureNativeUnitalCut left right :=
  pureNativeUnitalCut_confluent_of_rootPeaks pureNativeUnitalCut_rootPeaks toLeft toRight

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.NativeJudgement
