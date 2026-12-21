import CubicalNativeScopedKanSelection

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.ConvertedResidualView

open ScheduledRussellProducts (Small)
open FormationCompiler (Derivation)
open GeneratedFormation (Names Resolver Certificate Descriptor certify)
open ResidualReceiptCatalogue (ScopedProof View)
open ScopedKanSelection (Atom Atoms Named AtomReader)

universe u

variable {K : Type u}

inductive Key (K : Type u) where
  | original (code : K)
  | conversion (formation : Descriptor) (iso : Nat) (inside : Key K)
  deriving DecidableEq

/-- An exact residual key can be extended through literal conversions.
    The inner key already names the whole typed premise, including its
    scope. Only the actual formation and isomorphism need new names. -/
inductive Coded (base : View K) (names : Names) (atoms : Atoms) : ScopedProof → Type (max 1 u) where
  | original {site : ScopedProof} (code : K) (named : base.key site = some code) : Coded base names atoms site
  | conversion {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {A B : Small c}
      {a : Section A} {form : Derivation c B} {iso : FibrantIso A B}
      {proof : NativeJudgement true scope a}
      (formation : Certificate names form) (isoName : Named atoms (.iso iso))
      (inside : Coded base names atoms (ScopedProof.ofProof (pack proof))) :
      Coded base names atoms (ScopedProof.ofProof (pack (.convert form iso proof)))

namespace Coded

variable {base : View K} {names : Names} {atoms : Atoms}

def key : {site : ScopedProof} → Coded base names atoms site → Key K
  | _, .original code _ => .original code
  | _, .conversion formation iso proof => .conversion formation.descriptor iso.index proof.key

private theorem formation_same {c : Presheaf.{0}} {A B : Small c}
    {first : Derivation c A} {next : Derivation c B}
    (left : Certificate names first) (right : Certificate names next) (same : left.descriptor = right.descriptor) :
    A = B ∧ HEq first next :=
  ExpectedType.mk.inj (eq_of_heq (Sigma.mk.inj ((Certificate.compare_exact left right).mp same)).2)

private theorem scopeAndProof {c c' : Presheaf.{0}} {n n' : Nat} {scope : Telescope c n} {scope' : Telescope c' n'}
    {A : Small c} {A' : Small c'} {a : Section A} {a' : Section A'}
    (proof : NativeJudgement true scope a) (next : NativeJudgement true scope' a')
    (same : ScopedProof.ofProof (pack proof) = ScopedProof.ofProof (pack next)) :
    c = c' ∧ n = n' ∧ HEq scope scope' ∧ HEq (pack proof) (pack next) :=
  ScopedProof.mk.inj same

/-- The lifted structural key reflects equality of the whole native
    proof. Scope equality comes from the recursively decoded premise. -/
theorem reflects {site next : ScopedProof} (left : Coded base names atoms site)
    (right : Coded base names atoms next) (same : left.key = right.key) : site = next := by
  induction left generalizing next with
  | original code named =>
    cases right <;> simp only [key, Key.original.injEq, reduceCtorEq] at same
    rename_i nextSite nextCode nextNamed
    exact base.reflects (same ▸ named) nextNamed
  | @conversion c n scope A B a form iso proof formation isoName inside ih =>
    cases right <;> simp only [key, Key.conversion.injEq, reduceCtorEq] at same
    rename_i c' n' scope' A' B' a' form' iso' proof' formation' isoName' inside'
    obtain ⟨context, count, sameScope, samePacked⟩ := scopeAndProof proof proof' (ih inside' same.2.2)
    subst c'
    subst n'
    have sameScope := eq_of_heq sameScope
    subst scope'
    obtain ⟨sameBefore, sameValue, sameChild⟩ := NativeCutProof.mk.inj (eq_of_heq samePacked)
    subst A'
    have sameValue := eq_of_heq sameValue
    subst a'
    have sameChild := eq_of_heq sameChild
    subst proof'
    obtain ⟨sameAfter, sameForm⟩ := formation_same formation formation' same.1
    subst B'
    have sameForm := eq_of_heq sameForm
    subst form'
    have sameIso : iso = iso' := eq_of_heq (Atom.iso.inj (isoName.same isoName' same.2.1)).2.2.2
    subst iso'
    rfl

end Coded

variable (base : View K) {names : Names} {atoms : Atoms} (forms : Resolver names) (read : AtomReader atoms)

private def original (site : ScopedProof) : Option (Coded base names atoms site) :=
  (base.key site).attach.map fun found => .original found.val found.property

/-- Reuse the earlier exact view when it has a key. Otherwise
    certify literal conversion wrappers around a nameable premise. -/
def quote : {c : Presheaf.{0}} → {n : Nat} → {scope : Telescope c n} → {A : Small c} →
    {a : Section A} → (proof : NativeJudgement true scope a) → Option (Coded base names atoms (ScopedProof.ofProof (pack proof)))
  | _, _, _, _, _, .convert form iso operand =>
    (original base (ScopedProof.ofProof (pack (.convert form iso operand)))).orElse fun _ =>
      match certify forms form, read (.iso iso) with
      | some formation, some isoName =>
        (quote operand).map fun inside => .conversion formation isoName inside
      | _, _ => none
  | _, _, _, _, _, proof => original base (ScopedProof.ofProof (pack proof))
termination_by structural _ _ _ _ _ proof => proof

def view : View (Key K) where
  key site := ((quote base forms read site.proof.proof).map Coded.key)
  reflects := by
    intro first next code before after
    obtain ⟨left, _, firstKey⟩ := Option.map_eq_some_iff.mp before
    obtain ⟨right, _, nextKey⟩ := Option.map_eq_some_iff.mp after
    exact left.reflects right (firstKey.trans nextKey.symm)

theorem conversion_available {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {A B : Small c}
    {a : Section A} (form : Derivation c B) (iso : FibrantIso A B) (proof : NativeJudgement true scope a)
    (formed : (certify forms form).isSome = true) (isomorphism : (read (.iso iso)).isSome = true)
    (operand : ((view base forms read).key (ScopedProof.ofProof (pack proof))).isSome = true) :
    ((view base forms read).key (ScopedProof.ofProof (pack (.convert form iso proof)))).isSome = true := by
  obtain ⟨formation, readForm⟩ := Option.isSome_iff_exists.mp formed
  obtain ⟨isoName, readIso⟩ := Option.isSome_iff_exists.mp isomorphism
  change ((quote base forms read proof).map Coded.key).isSome = true at operand
  rw [Option.isSome_map] at operand
  obtain ⟨inside, readInside⟩ := Option.isSome_iff_exists.mp operand
  change ((quote base forms read (.convert form iso proof)).map Coded.key).isSome = true
  rw [Option.isSome_map]
  simp only [quote, readForm, readIso, readInside, Option.map_some]
  cases original base (ScopedProof.ofProof (pack (.convert form iso proof))) <;> rfl

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.ConvertedResidualView
