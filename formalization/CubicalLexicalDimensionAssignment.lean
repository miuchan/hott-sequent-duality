import CubicalLexicalRetainedVariables

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma

open BoundSides (Dimension)
open DependentPaths (scopedPosition)

namespace LexicalSubstitution

/-- Assign the new source dimension a word in the existing target
scope, leaving every ordinary replacement unchanged. -/
def assignDimension (sigma : LexicalSubstitution n d m e) (word : Dimension e) :
    LexicalSubstitution n (d+1) m e :=
  ⟨sigma.variable, Fin.cases word sigma.dimension⟩

namespace Geometry

variable {old new : Presheaf.{0}} {n m : Nat}
variable {source : Telescope old n} {target : Telescope new m}
variable {sigma : LexicalSubstitution n source.dimensionCount m target.dimensionCount}

def assignDimension (geometry : Geometry source target sigma) (word : Dimension target.dimensionCount) :
    Geometry (.dimension source) target (sigma.assignDimension word) where
  map := MixedSubstitution.pairDimension geometry.map (scopedPosition target word)
  code := .dimension geometry.code (scopedPosition target word)
  coordinate_eq index := by
    refine Fin.cases ?_ (fun earlier => ?_) index
    · exact Map.equal_of_apply_eq (fun _ => rfl)
    · apply Map.equal_of_apply_eq
      intro d point
      exact congrArg (fun position => position.apply point) (geometry.coordinate_eq earlier)

theorem assignDimension_projects (geometry : Geometry source target sigma) (word : Dimension target.dimensionCount) :
    (geometry.assignDimension word).map.thenMap (forgetDimension old) = geometry.map :=
  Map.equal_of_apply_eq (fun _ => rfl)

end Geometry

end LexicalSubstitution

namespace Lexical

namespace SubstitutionContext

def assignDimension (ctx : SubstitutionContext) (word : Dimension ctx.target.dimensionCount) : SubstitutionContext :=
  ⟨.dimension ctx.source, ctx.target, ctx.written.assignDimension word, ctx.geometry.assignDimension word,
    ctx.sourceDecls.dimensionExtension, ctx.targetDecls⟩

end SubstitutionContext

namespace RetainedVariables

variable {ctx : SubstitutionContext}

/-- A dimension assignment affects the actual cube but keeps the
provenance of each retained ordinary declaration. -/
def assignDimension (retained : RetainedVariables ctx) (word : Dimension ctx.target.dimensionCount) :
    RetainedVariables (ctx.assignDimension word) := by
  intro index
  let previous := retained index
  exact ⟨previous.targetIndex, previous.written,
    previous.fields.underMaps (forgetDimension ctx.old) (Map.identityMap ctx.new)
      (ctx.geometry.assignDimension word).map (ctx.geometry.assignDimension_projects word).symm⟩

end RetainedVariables

namespace DimensionAssignmentExample

open PresheafNat (terminal fibrantNat)

private abbrev ordinary := Telescope.term (.empty terminal) fibrantNat
private abbrev target := Telescope.dimension ordinary
private def targetDecls : VariableDeclarations target :=
  (VariableDeclarations.termExtension (VariableDeclarations.default (.empty terminal)) (.given fibrantNat)).dimensionExtension

private def negative : Dimension target.dimensionCount := .literal (0 : Fin 1) false
private def unchanged : SubstitutionContext :=
  ⟨target, target, .identity, LexicalSubstitution.Geometry.identity target, targetDecls, targetDecls⟩

private def changed : SubstitutionContext := unchanged.assignDimension negative

private def retained : RetainedVariables changed :=
  (RetainedVariables.identity target targetDecls).assignDimension negative

private def site : changed.new.At 0 := ⟨⟨(), (7 : Nat)⟩, DependentPaths.coordinate (.bottom : Dimension 0)⟩

theorem signed_assignment_at_lower_vertex :
    (changed.geometry.map.apply site).2 = DependentPaths.coordinate (.top : Dimension 0) :=
  rfl

theorem retained_numerator (host : LexicalHost) :
    ((retained.recheck host (0 : Fin 1)).reading.member.member.apply site).2 = (7 : Nat) := by
  change ((targetDecls.readVariable 0).member.member.apply site).2 = _
  rw [VariableDeclarations.readVariable_member]
  rfl

/-- A nonidentity assignment relates the actual lookup at the two
telescopes of the example, for any host. -/
theorem retained_variable_checked (host : LexicalHost) :
    synthesizeWithDeclarations host changed.target changed.targetDecls (changed.written.variable (0 : Fin 1)) =
      some ((retained.recheck host (0 : Fin 1)).reading) :=
  (retained.recheck host (0 : Fin 1)).accepts

end DimensionAssignmentExample

end Lexical

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma
