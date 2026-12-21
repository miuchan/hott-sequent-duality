import CubicalNativeRecursiveSystemEquality
import CubicalPresheafNatElimination

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat

open BoundSides (CubeSub)
open FormationCompiler (Comparison Derivation)
open ScheduledRussellProducts (Small)

def terminalMap (base : Presheaf.{0}) : Map base PresheafNat.terminal :=
  ⟨fun _ => (), fun _ _ => rfl⟩

abbrev natural (base : Presheaf.{0}) : Small base :=
  PresheafNat.fibrantNat.reindex (terminalMap base)

def naturalForm (base : Presheaf.{0}) : Derivation base (natural base) :=
  .pull (.given PresheafNat.fibrantNat) (terminalMap base)

variable {c : Presheaf.{0}}

def zero : Section (natural c) :=
  ⟨⟨fun point => ⟨point, (0 : Nat)⟩, fun _ _ => rfl⟩, fun _ => rfl⟩

def successorMap : Map (natural c).family.total (natural c).family.total :=
  ⟨fun point => ⟨point.1, Nat.succ point.2⟩, fun _ _ => rfl⟩

def successor (value : Section (natural c)) : Section (natural c) :=
  ⟨value.member.thenMap successorMap, fun point => value.indexed point⟩

variable {motive : Small (natural c).family.total}

def stepIndex (motive : Small (natural c).family.total) :
    Map motive.family.total (natural c).family.total :=
  motive.family.projection.thenMap successorMap

/-- The successor method is in the actual two-declaration context:
the predecessor and the recursive result at that predecessor. -/
structure Methods (motive : Small (natural c).family.total) where
  atZero : Section (motive.reindex (zero (c := c)).member)
  atStep : Section (motive.reindex (stepIndex motive))

namespace Methods

variable (methods : Methods motive)

def project {base old : Presheaf.{0}} {F : Small old} {f : Map base old}
    (term : Section (F.reindex f)) : Map base F.family.total :=
  term.member.thenMap (F.family.reindexFamilyMap f).value

private def fibreValue {base old : Presheaf.{0}} {F : Small old} {f : Map base old}
    (term : Section (F.reindex f)) (point : base.At d) : F.family.fibre (f.apply point) :=
  cast (congrArg (fun parameter => F.family.fibre (f.apply parameter)) (term.indexed point))
    (term.member.apply point).2

private theorem project_value {base old : Presheaf.{0}} {F : Small old} {f : Map base old}
    (term : Section (F.reindex f)) (point : base.At d) :
    (project term).apply point = ⟨f.apply point, fibreValue term point⟩ :=
  Sigma.ext (congrArg f.apply (term.indexed point)) (cast_heq _ _).symm

private theorem fibreValue_natural {base old : Presheaf.{0}} {F : Small old} {f : Map base old}
    (term : Section (F.reindex f)) (point : base.At d) (sub : CubeSub d e) :
    HEq (F.family.restrict (fibreValue term point) sub)
      (fibreValue term (base.restrict point sub)) := by
  have same :=
    (congrArg (fun value => F.family.total.restrict value sub) (project_value term point)).symm.trans
      (((project term).natural point sub).trans (project_value term (base.restrict point sub)))
  exact (Sigma.mk.inj same).2

/-- Compute in the actual dependent fibre of the selected numeral. -/
def evaluate (point : c.At d) : (value : Nat) → motive.family.fibre ⟨point, value⟩
  | 0 => fibreValue methods.atZero point
  | value+1 => fibreValue methods.atStep ⟨⟨point, value⟩, evaluate point value⟩

theorem evaluate_natural (point : c.At d) (value : Nat) (sub : CubeSub d e) :
    motive.family.restrict (methods.evaluate point value) sub =
      methods.evaluate (c.restrict point sub) value := by
  induction value with
  | zero => exact eq_of_heq (fibreValue_natural methods.atZero point sub)
  | succ value ih =>
    have moved := fibreValue_natural methods.atStep ⟨⟨point, value⟩, methods.evaluate point value⟩ sub
    change HEq (motive.family.restrict (methods.evaluate point (value + 1)) sub)
      (fibreValue methods.atStep ⟨⟨c.restrict point sub, value⟩, motive.family.restrict (methods.evaluate point value) sub⟩) at moved
    let step (result : motive.family.fibre ⟨c.restrict point sub, value⟩) :
        motive.family.fibre ⟨c.restrict point sub, value + 1⟩ :=
      fibreValue methods.atStep ⟨⟨c.restrict point sub, value⟩, result⟩
    exact (eq_of_heq moved).trans (congrArg step ih)

def recursor : Section motive :=
  ⟨⟨fun point => ⟨point, methods.evaluate point.1 point.2⟩, fun point sub =>
    Sigma.ext rfl (heq_of_eq (methods.evaluate_natural point.1 point.2 sub))⟩, fun _ => rfl⟩

/-- The scrutinee actually selects the result formation. -/
def eliminate (value : Section (natural c)) : Section (motive.reindex value.member) :=
  methods.recursor.pull value.member

theorem zero_beta : methods.eliminate zero = methods.atZero := by
  symm
  apply section_eq_of_member
  apply Section.recover_unique (Comparison.canonical motive zero.member) (methods.recursor.along zero.member)
  intro d site
  exact project_value methods.atZero site

/-- The actual dependent substitution of the predecessor and its
recursive result for the two successor-method declarations. -/
def successorSubstitution (value : Section (natural c)) : Map c motive.family.total :=
  value.member.thenMap methods.recursor.member

theorem successorSubstitution_step (value : Section (natural c)) :
    (methods.successorSubstitution value).thenMap (stepIndex motive) = (successor value).member :=
  Map.equal_of_apply_eq (fun _ => rfl)

theorem successor_beta_total (value : Section (natural c)) :
    project (methods.eliminate (successor value)) =
      (methods.successorSubstitution value).thenMap (project methods.atStep) := by
  apply Map.equal_of_apply_eq
  intro d site
  exact (Section.recover_value (Comparison.canonical motive (successor value).member)
    (methods.recursor.along (successor value).member) site).trans
    (project_value methods.atStep ((methods.successorSubstitution value).apply site)).symm

/-- A numeral produces a finite graph of its genuinely dependent
method calls, including the precise result fibre. -/
def compile (point : c.At d) : (value : Nat) → ReadyCuts.Rooted (motive.family.fibre ⟨point, value⟩)
  | 0 => .atom (fibreValue methods.atZero point)
  | value+1 => (compile point value).map (fun result => fibreValue methods.atStep ⟨⟨point, value⟩, result⟩)

theorem compile_exact (point : c.At d) (value : Nat) :
    (methods.compile point value).canonical = methods.evaluate point value := by
  induction value with
  | zero => exact ReadyCuts.Rooted.canonical_atom _
  | succ value ih =>
    let step (result : motive.family.fibre ⟨point, value⟩) : motive.family.fibre ⟨point, value + 1⟩ :=
      fibreValue methods.atStep ⟨⟨point, value⟩, result⟩
    exact (ReadyCuts.Rooted.canonical_map (methods.compile point value) step).trans (congrArg step ih)

end Methods
end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat
