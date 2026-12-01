import CubicalParameterDecoratedNormalization
import CubicalParameterIdentityComparison

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma

open ScheduledRussellProducts (Small)
open FormationCompiler (Derivation)

/-- A synthesized surface term carries the checked type, section, and
the written proof with any actual local conversion certificates. -/
structure SurfaceReading {context : Presheaf.{0}} (scope : Telescope context count) where
  type : Small context
  member : Section type
  term : ParameterDecorated scope member

/-- The result of checking a term at a particular declared formation. -/
structure SurfaceAt {context : Presheaf.{0}} (scope : Telescope context count)
    {type : Small context} (form : Derivation context type) where
  member : Section type
  term : ParameterDecorated scope member
  formation : term.read.formation = form

namespace SurfaceReading

variable {context : Presheaf.{0}} {scope : Telescope context count}

def ofDecorated {type : Small context} {member : Section type}
    (term : ParameterDecorated scope member) : SurfaceReading scope :=
  ⟨type, member, term⟩

abbrev formation (reading : SurfaceReading scope) : Derivation context reading.type :=
  reading.term.read.formation

def inferredMember (reading : SurfaceReading scope) : InferredMember context :=
  ⟨reading.type, reading.member, reading.formation⟩

@[simp] theorem ofDecorated_inferredMember {type : Small context} {member : Section type}
    (term : ParameterDecorated scope member) :
    (ofDecorated term).inferredMember = term.inferredMember :=
  rfl

def coerce {type : Small context} (reading : SurfaceReading scope)
    (registry : Conversions) (form : Derivation context type) : Option (SurfaceAt scope form) :=
  (registry.query reading.formation form).map fun iso =>
    ⟨convert iso reading.member, .convert form iso reading.term, rfl⟩

theorem coerce_exact {type : Small context} (reading : SurfaceReading scope)
    (registry : Conversions) (form : Derivation context type) (result : SurfaceAt scope form) :
    reading.coerce registry form = some result ↔
      ∃ iso, registry.query reading.formation form = some iso ∧
        result = ⟨convert iso reading.member, .convert form iso reading.term, rfl⟩ := by
  unfold coerce
  rw [Option.map_eq_some_iff]
  constructor
  · rintro ⟨iso, found, same⟩
    exact ⟨iso, found, same.symm⟩
  · rintro ⟨iso, found, same⟩
    exact ⟨iso, found, same.symm⟩

theorem coerce_tree {type : Small context} (reading : SurfaceReading scope)
    (registry : Conversions) (form : Derivation context type) {result : SurfaceAt scope form}
    (found : reading.coerce registry form = some result) :
    result.term.ruleTree = reading.term.ruleTree := by
  obtain ⟨_, _, rfl⟩ := (reading.coerce_exact registry form result).mp found
  rfl

def pull {new : Presheaf.{0}} (reading : SurfaceReading scope)
    (target : Telescope new newCount) (change : Map new context) : SurfaceReading target :=
  ofDecorated (reading.term.pull target change)

theorem pull_reading {new : Presheaf.{0}} (reading : SurfaceReading scope)
    (target : Telescope new newCount) (change : Map new context) :
    (reading.pull target change).inferredMember =
      ⟨reading.type.reindex change, reading.member.pull change, .pull reading.formation change⟩ :=
  congrArg (InferredMember.mk _ (reading.member.pull change))
    (ParameterDecorated.pull_formation reading.term target change)

theorem pull_tree {new : Presheaf.{0}} (reading : SurfaceReading scope)
    (target : Telescope new newCount) (change : Map new context) :
    (reading.pull target change).term.ruleTree = reading.term.ruleTree := by
  change (reading.term.pull target change).ruleTree = reading.term.ruleTree
  rw [← ParameterDecorated.read_tree, ParameterDecorated.pull,
    NativeJudgement.eliminateDecoratedAlong_read, NativeJudgement.eliminateAlong_tree, ParameterDecorated.read_tree]

/-- Expose an annotated type below structural pulls. Record the
canonical comparison as a local conversion of the original operand. -/
def expose (reading : SurfaceReading scope) : SurfaceReading scope :=
  let rebuilt := reading.formation.rebuild (Map.identityMap context)
  let iso := rebuilt.comparison.identityIso
  let inverse : FibrantIso reading.type rebuilt.value :=
    ⟨iso.backward, iso.forward, iso.forward_backward, iso.backward_forward,
      iso.backward_preserves, iso.forward_preserves⟩
  ofDecorated (.convert rebuilt.tree inverse reading.term)

theorem expose_formation (reading : SurfaceReading scope) :
    reading.expose.formation = (reading.formation.rebuild (Map.identityMap context)).tree := rfl

theorem expose_member (reading : SurfaceReading scope) :
    reading.expose.member = reading.member.rebuilt reading.formation (Map.identityMap context) := by
  let rebuilt := reading.formation.rebuild (Map.identityMap context)
  apply section_eq_of_member
  apply Section.recover_unique rebuilt.comparison (reading.member.along (Map.identityMap context))
  intro d site
  exact rebuilt.comparison.identityIso.forward_backward (reading.member.member.apply site)

theorem expose_tree (reading : SurfaceReading scope) : reading.expose.term.ruleTree = reading.term.ruleTree := rfl

end SurfaceReading

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma
