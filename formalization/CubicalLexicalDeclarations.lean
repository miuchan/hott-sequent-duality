import CubicalParameterExpectedType

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma

open FormationCompiler (Derivation)
open ScheduledRussellProducts (Small)

/-- A variable's formation lives at its actual binder prefix.
Context extensions leave the prefix data unchanged and build the
appropriate parameter map when that variable is read. -/
abbrev VariableDeclarations {context : Presheaf.{0}} (scope : Telescope context count) :=
  (index : Fin count) → Derivation (scope.field index).prefixContext (scope.field index).type

namespace VariableDeclarations

def default {context : Presheaf.{0}} (scope : Telescope context count) : VariableDeclarations scope :=
  fun index => .given (scope.field index).type

def termExtension {context : Presheaf.{0}} {scope : Telescope context count} (decl : VariableDeclarations scope)
    {type : Small context} (form : Derivation context type) : VariableDeclarations (.term scope type) :=
  Fin.cases (motive := fun index => Derivation ((Telescope.term scope type).field index).prefixContext
    ((Telescope.term scope type).field index).type) form decl

def dimensionExtension {context : Presheaf.{0}} {scope : Telescope context count} (decl : VariableDeclarations scope) :
    VariableDeclarations (.dimension scope) := decl

def faceExtension {context : Presheaf.{0}} {scope : Telescope context count} (decl : VariableDeclarations scope)
    (guard : Face context) : VariableDeclarations (.face scope guard) := decl

def variableForm {context : Presheaf.{0}} {scope : Telescope context count}
    (decl : VariableDeclarations scope) (index : Fin count) : Derivation context (variableType scope index) :=
  .pull (decl index) (scope.field index).parameter

/-- Exact lookup reads the ordinary variable itself with the declared
formation pulled along the actual dependency projection. -/
def readVariable {context : Presheaf.{0}} {scope : Telescope context count}
    (decl : VariableDeclarations scope) (index : Fin count) : SurfaceReading scope :=
  SurfaceReading.ofDecorated (.convert (decl.variableForm index) (FibrantIso.identity _) (.variable scope index))

theorem default_variableForm {context : Presheaf.{0}} (scope : Telescope context count) (index : Fin count) :
    (default scope).variableForm index = variableFormation scope index := rfl

theorem readVariable_member {context : Presheaf.{0}} {scope : Telescope context count}
    (decl : VariableDeclarations scope) (index : Fin count) :
    (decl.readVariable index).member = variableSection scope index := by
  apply section_eq_of_member
  exact Map.equal_of_apply_eq fun _ => rfl

theorem readVariable_formation {context : Presheaf.{0}} {scope : Telescope context count}
    (decl : VariableDeclarations scope) (index : Fin count) :
    (decl.readVariable index).formation = decl.variableForm index := rfl

theorem readVariable_tree {context : Presheaf.{0}} {scope : Telescope context count}
    (decl : VariableDeclarations scope) (index : Fin count) :
    (decl.readVariable index).term.ruleTree = .node .leaf [] := rfl

@[simp] theorem termExtension_zero {context : Presheaf.{0}} {scope : Telescope context count}
    (decl : VariableDeclarations scope) {type : Small context} (form : Derivation context type) :
    decl.termExtension form 0 = form := rfl

@[simp] theorem termExtension_succ {context : Presheaf.{0}} {scope : Telescope context count}
    (decl : VariableDeclarations scope) {type : Small context} (form : Derivation context type) (index : Fin count) :
    decl.termExtension form index.succ = decl index := rfl

@[simp] theorem dimensionExtension_apply {context : Presheaf.{0}} {scope : Telescope context count}
    (decl : VariableDeclarations scope) (index : Fin count) : decl.dimensionExtension index = decl index := rfl

@[simp] theorem faceExtension_apply {context : Presheaf.{0}} {scope : Telescope context count}
    (decl : VariableDeclarations scope) (guard : Face context) (index : Fin count) :
    decl.faceExtension guard index = decl index := rfl

end VariableDeclarations

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma
