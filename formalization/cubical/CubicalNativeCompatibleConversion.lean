import CubicalNativePathReplayConservativity

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.NativeJudgement

open ScheduledRussellProducts (Small)
open SimpleFunctions (ReductionPath)
open LexicalRussell.Direct.CutSource.NativeCutProof (replacePremise)

variable {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {A : Small c} {a : Section A}

/-- A typed compatible step in either direction, retaining its exact
indexed type and section. -/
abbrev SignedCompatibleStep (roots : RootRelation) {A : Small c} {a : Section A}
    (first next : NativeJudgement true s a) : Prop :=
  CompatibleStep roots first next ∨ CompatibleStep roots next first

private theorem lift_signedCompatible {roots : RootRelation} {first next : NativeJudgement true s a}
    (path : ReductionPath (SignedCompatibleStep roots) first next)
    {out : Presheaf.{0}} {m : Nat} {target : Telescope out m} {B : Small out} {value : Section B}
    (plug : NativeJudgement true s a → NativeJudgement true target value)
    (position : ∀ {left right}, CompatibleStep roots left right → CompatibleStep roots (plug left) (plug right)) :
    ReductionPath (SignedCompatibleStep roots) (plug first) (plug next) :=
  path.lift plug (fun edge => .single (edge.imp position position))

private theorem replacePremise_self {Index : Type} [DecidableEq Index] {Premise : Index → Type u}
    (before : ∀ i, Premise i) (row : Index) (value : Premise row) :
    replacePremise before row value row = value := by
  unfold replacePremise
  rw [dite_eq_left (Eq.refl row)]

private theorem replacePremise_rebuild {Index : Type} [DecidableEq Index] {Premise : Index → Type u}
    (before after : ∀ i, Premise i) (row : Index)
    (unchanged : ∀ j, j ≠ row → before j = after j) :
    replacePremise before row (after row) = after := by
  funext j
  by_cases selected : j = row
  · subst j
    exact replacePremise_self before row (after row)
  · rw [replacePremise, dite_eq_right selected]
    exact unchanged j selected

private theorem replacePremise_original {Index : Type} [DecidableEq Index] {Premise : Index → Type u}
    (before : ∀ i, Premise i) (row : Index) :
    replacePremise before row (before row) = before :=
  replacePremise_rebuild before before row (fun _ _ => rfl)

/-- Expand a step by replaying the finite signed conversion of its
actual root at the same typed position. For a Path endpoint or Kan
wall, only the chosen entry of the dependent table is changed. -/
theorem CompatibleStep.expand_conversion {old new : RootRelation}
    (replay : ∀ {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {A : Small c} {a : Section A}
      {first next : NativeJudgement true s a}, new.moves first next → ReductionPath (SignedCompatibleStep old) first next)
    {first next : NativeJudgement true s a} (step : CompatibleStep new first next) :
    ReductionPath (SignedCompatibleStep old) first next := by
  induction step with
  | root moved => exact replay moved
  | underCut code _ ih => exact lift_signedCompatible ih (NativeJudgement.substitute rfl code) (fun edge => .underCut code edge)
  | lambda form _ ih => exact lift_signedCompatible ih (NativeJudgement.lambda form) (fun edge => .lambda form edge)
  | applyFn form arg _ ih => exact lift_signedCompatible ih (fun proof => NativeJudgement.apply form proof arg) (fun edge => .applyFn form arg edge)
  | applyArg form fn _ ih => exact lift_signedCompatible ih (NativeJudgement.apply form fn) (fun edge => .applyArg form fn edge)
  | pairLeft form tail _ ih => exact lift_signedCompatible ih (fun proof => NativeJudgement.pair form proof tail) (fun edge => .pairLeft form tail edge)
  | pairRight form head _ ih => exact lift_signedCompatible ih (NativeJudgement.pair form head) (fun edge => .pairRight form head edge)
  | first form _ ih => exact lift_signedCompatible ih (NativeJudgement.first form) (fun edge => .first form edge)
  | second form _ ih => exact lift_signedCompatible ih (NativeJudgement.second form) (fun edge => .second form edge)
  | convert form iso _ ih => exact lift_signedCompatible ih (NativeJudgement.convert form iso) (fun edge => .convert form iso edge)
  | path _ ih => exact lift_signedCompatible ih (NativeJudgement.path) (fun edge => .path edge)
  | pathBody boundary fit _ ih => exact lift_signedCompatible ih (fun proof => NativeJudgement.pathAt boundary proof fit) (fun edge => .pathBody boundary fit edge)
  | pathApply form line position _ ih => exact lift_signedCompatible ih (fun proof => NativeJudgement.pathApply form line proof position) (fun edge => .pathApply form line position edge)
  | kanCap faces form walls fit _ ih => exact lift_signedCompatible ih (fun proof => NativeJudgement.kan faces form proof walls fit) (fun edge => .kanCap faces form walls fit edge)
  | glueBase formed part fit _ ih => exact lift_signedCompatible ih (fun proof => NativeJudgement.glue formed proof part fit) (fun edge => .glueBase formed part fit edge)
  | gluePart formed base fit _ ih => exact lift_signedCompatible ih (fun proof => NativeJudgement.glue formed base proof fit) (fun edge => .gluePart formed base fit edge)
  | unglue formed _ ih => exact lift_signedCompatible ih (NativeJudgement.unglue formed) (fun edge => .unglue formed edge)
  | russellCode meaning body _ ih => exact lift_signedCompatible ih (fun proof => NativeJudgement.russell meaning proof body) (fun edge => .russellCode meaning body edge)
  | russellValue meaning head _ ih => exact lift_signedCompatible ih (NativeJudgement.russell meaning head) (fun edge => .russellValue meaning head edge)
  | @pathEndpoint c count s ambient member ends body fit before after row _ siblings ih =>
    let plug := fun proof => NativeJudgement.pathAt (replacePremise before row proof) body fit
    have through : ∀ {first next}, CompatibleStep old first next → CompatibleStep old (plug first) (plug next) := by
      intro first next move
      apply CompatibleStep.pathEndpoint body fit row
      · simpa only [replacePremise_self] using move
      · intro j unchanged
        simp only [replacePremise, dite_eq_right unchanged]
    have path := lift_signedCompatible ih plug through
    simpa only [plug, replacePremise_original, replacePremise_rebuild before after row siblings] using path
  | @kanWall c count s arity faces ambient form cap sides base fit before after row _ siblings ih =>
    let plug := fun proof => NativeJudgement.kan faces form base (replacePremise before row proof) fit
    have through : ∀ {first next}, CompatibleStep old first next → CompatibleStep old (plug first) (plug next) := by
      intro first next move
      apply CompatibleStep.kanWall faces form base fit row
      · simpa only [replacePremise_self] using move
      · intro j unchanged
        simp only [replacePremise, dite_eq_right unchanged]
    have path := lift_signedCompatible ih plug through
    simpa only [plug, replacePremise_original, replacePremise_rebuild before after row siblings] using path


end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.NativeJudgement

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.NativeCutProof

open ScheduledRussellProducts (Small)
open SimpleFunctions (ReductionPath)
open NativeJudgement (CompatibleStep SignedCompatibleStep)

variable {c : Presheaf.{0}} {n : Nat} {s : Telescope c n}

/-- Every finite symmetric packed compatible path stays in its actual
proof fibre. This applies to either orientation of each packed step. -/
theorem Compatible.symmetricConversion_fibre {roots : NativeJudgement.RootRelation} {first next : NativeCutProof s}
    (path : SymmetricConversion (Compatible roots) first next) :
    ∃ proof : NativeJudgement true s first.member,
      next = ⟨first.type, first.member, proof⟩ ∧ ReductionPath (SignedCompatibleStep roots) first.proof proof := by
  induction path with
  | refl => exact ⟨_, rfl, .refl _⟩
  | more edge _ rest =>
    rcases edge with forward | backward
    · cases forward with
      | atProof move =>
        obtain ⟨proof, endpoint, trailing⟩ := rest
        exact ⟨proof, endpoint, .more (.inl move) trailing⟩
    · cases backward with
      | atProof move =>
        obtain ⟨proof, endpoint, trailing⟩ := rest
        exact ⟨proof, endpoint, .more (.inr move) trailing⟩

/-- At fixed proof indices, the packed finite zigzag is equivalent to
the typed zigzag. No equality on auxiliary formation data is imposed. -/
theorem Compatible.symmetricConversion_atProof_iff {roots : NativeJudgement.RootRelation}
    {A : Small c} {value : Section A} {first next : NativeJudgement true s value} :
    SymmetricConversion (Compatible roots) ⟨A, value, first⟩ ⟨A, value, next⟩ ↔
      ReductionPath (SignedCompatibleStep roots) first next := by
  constructor
  · intro packed
    obtain ⟨last, same, typed⟩ := Compatible.symmetricConversion_fibre packed
    have exactLast : next = last := eq_of_heq (NativeCutProof.mk.inj same).2.2
    exact exactLast.symm ▸ typed
  · intro typed
    exact typed.lift (NativeCutProof.mk A value) (fun edge => .single (edge.imp Compatible.atProof Compatible.atProof))

/-- A packed compatible step expands when each typed root does. -/
theorem Compatible.expand_conversion {old new : NativeJudgement.RootRelation}
    (replay : ∀ {ctx : Presheaf.{0}} {m : Nat} {scope : Telescope ctx m} {A : Small ctx} {value : Section A}
      {first next : NativeJudgement true scope value}, new.moves first next →
        ReductionPath (SignedCompatibleStep old) first next)
    {first next : NativeCutProof s} (move : Compatible new first next) : SymmetricConversion (Compatible old) first next := by
  cases move with
  | atProof typed => exact Compatible.symmetricConversion_atProof_iff.mpr (typed.expand_conversion replay)

/-- The expansion also applies to complete finite zigzags of compatible
steps, reversing the entire expanded path for a backward step. -/
theorem Compatible.expand_symmetricConversion {old new : NativeJudgement.RootRelation}
    (replay : ∀ {ctx : Presheaf.{0}} {m : Nat} {scope : Telescope ctx m} {A : Small ctx} {value : Section A}
      {first next : NativeJudgement true scope value}, new.moves first next →
        ReductionPath (SignedCompatibleStep old) first next)
    {first next : NativeCutProof s} (path : SymmetricConversion (Compatible new) first next) :
    SymmetricConversion (Compatible old) first next :=
  path.lift id (fun edge => edge.elim (Compatible.expand_conversion replay) (fun backward => (backward.expand_conversion replay).reverse))

/-- Packed root registries can supply their existing packed replay;
the fibre equivalence gives exactly the typed hypothesis for expansion. -/
theorem PackedRoots.expand_symmetricConversion (old new : PackedRoots)
    (replay : ∀ {ctx : Presheaf.{0}} {m : Nat} {scope : Telescope ctx m} {first next : NativeCutProof scope},
      new.moves first next → SymmetricConversion (Compatible old.align) first next)
    {first next : NativeCutProof s} (path : SymmetricConversion (Compatible new.align) first next) :
    SymmetricConversion (Compatible old.align) first next :=
  Compatible.expand_symmetricConversion (fun root => Compatible.symmetricConversion_atProof_iff.mp (replay root)) path

/-- Insert an entire packed symmetric conversion at one compatible,
well-typed premise position. -/
theorem Compatible.symmetricConversion_underPremise {roots : NativeJudgement.RootRelation}
    {A : Small c} {value : Section A} {first next : NativeJudgement true s value}
    (path : SymmetricConversion (Compatible roots) ⟨A, value, first⟩ ⟨A, value, next⟩)
    {out : Presheaf.{0}} {m : Nat} {target : Telescope out m} {B : Small out} {result : Section B}
    (plug : NativeJudgement true s value → NativeJudgement true target result)
    (position : ∀ {left right}, CompatibleStep roots left right → CompatibleStep roots (plug left) (plug right)) :
    SymmetricConversion (Compatible roots) ⟨B, result, plug first⟩ ⟨B, result, plug next⟩ := by
  apply Compatible.symmetricConversion_atProof_iff.mpr
  exact NativeJudgement.lift_signedCompatible (Compatible.symmetricConversion_atProof_iff.mp path) plug position

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.NativeCutProof
