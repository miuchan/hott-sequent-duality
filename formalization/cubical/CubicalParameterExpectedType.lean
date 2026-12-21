import CubicalParameterSurfaceReading

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma

open ScheduledRussellProducts (Small)
open FormationCompiler (Derivation)

structure ExpectedType (context : Presheaf.{0}) where
  type : Small context
  form : Derivation context type

/-- A visible formation in which to check the actual introduction,
together with its exact comparison to the requested type. -/
structure ExpectedPresentation {context : Presheaf.{0}} (expected : ExpectedType context) where
  type : Small context
  form : Derivation context type
  comparison : FibrantIso type expected.type

namespace ExpectedType

variable {context : Presheaf.{0}}

def direct (expected : ExpectedType context) : ExpectedPresentation expected :=
  ⟨expected.type, expected.form, FibrantIso.identity expected.type⟩

def rebuilt (expected : ExpectedType context) : ExpectedPresentation expected :=
  let localForm := expected.form.rebuild (Map.identityMap context)
  ⟨localForm.value, localForm.tree, localForm.comparison.identityIso⟩

end ExpectedType

namespace ExpectedPresentation

variable {context : Presheaf.{0}} {scope : Telescope context count} {expected : ExpectedType context}

/-- Restore the literal requested formation using only the actual
local isomorphism. A conversion registry is not consulted here. -/
def restore (presentation : ExpectedPresentation expected) (checked : SurfaceAt scope presentation.form) :
    SurfaceAt scope expected.form :=
  ⟨convert presentation.comparison checked.member, .convert expected.form presentation.comparison checked.term, rfl⟩

theorem restore_tree (presentation : ExpectedPresentation expected) (checked : SurfaceAt scope presentation.form) :
    (presentation.restore checked).term.ruleTree = checked.term.ruleTree :=
  rfl

theorem restore_reading (presentation : ExpectedPresentation expected) (checked : SurfaceAt scope presentation.form) :
    (SurfaceReading.ofDecorated (presentation.restore checked).term).inferredMember =
      ⟨expected.type, convert presentation.comparison checked.member, expected.form⟩ :=
  rfl

end ExpectedPresentation

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma
