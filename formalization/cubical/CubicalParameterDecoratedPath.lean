import CubicalParameterDecoratedNormalization

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.ParameterDecorated

open DependentPaths (Ambient Endpoints BoundaryMatches Interval siteMap endpointSite endpointPosition
  line evaluationSite applyHead abstractAt computedEndpoints)
open FormationCompiler (Comparison Derivation)

variable {context : Presheaf.{0}} {scope : Telescope context count} {ambient : Ambient context}

/-- The applications to which the direct operations apply exhibit the
actual formed line and the corresponding introduction constructor. -/
def declaredPathRedex {body : Section ambient} {ends : Endpoints ambient}
    (endpoints : ∀ side, ParameterDecorated scope (ends side))
    (term : ParameterDecorated (.dimension scope) body) (fit : BoundaryMatches body ends)
    (written : WrittenPosition scope) :
    ParameterDecorated scope (applyHead (line ends) (abstractAt body ends fit) written.interpret) :=
  .pathApply term.read.formation (line ends) (.pathAbstractAt endpoints term fit) written written.interpret rfl

private theorem abstractApply_specialization (form : Derivation _ ambient) (body : Section ambient)
    (ends : Endpoints ambient) (fit : BoundaryMatches body ends) (position : Map context Interval) :
    InferredMember.mk _
      (applyHead (line ends) (abstractAt body ends fit) position) (.pull form (evaluationSite (line ends) position)) =
      InferredMember.mk _ (body.pull (siteMap position)) (.pull form (siteMap position)) := by
  apply pulledMember_eq form (DependentPaths.expectedSite (endpoints := ends) position)
  intro d site
  let change := siteMap position
  exact (DependentPaths.abstractAt_apply_value body ends fit position site).trans
    (Section.recover_value (Comparison.canonical ambient change) (body.along change) site).symm

/-- β is actual mixed specialization of the written decorated body.
It preserves the dependent structure produced by specialization. -/
def pathBeta {body : Section ambient} (term : ParameterDecorated (.dimension scope) body)
    (written : WrittenPosition scope) : ParameterDecorated scope (body.pull (siteMap written.interpret)) :=
  term.pull scope (siteMap written.interpret)

theorem declaredPathBeta_exact {body : Section ambient} {ends : Endpoints ambient}
    (endpoints : ∀ side, ParameterDecorated scope (ends side))
    (term : ParameterDecorated (.dimension scope) body) (fit : BoundaryMatches body ends)
    (written : WrittenPosition scope) :
    (term.pathBeta written).inferredMember = (declaredPathRedex endpoints term fit written).inferredMember := by
  unfold pathBeta inferredMember
  rw [pull_formation]
  exact (abstractApply_specialization term.read.formation body ends fit written.interpret).symm

def inferredPathRedex {body : Section ambient} (term : ParameterDecorated (.dimension scope) body)
    (written : WrittenPosition scope) :
    ParameterDecorated scope
      (applyHead (line (computedEndpoints body)) (DependentPaths.abstract body) written.interpret) :=
  .pathApply term.read.formation (line (computedEndpoints body)) (.pathAbstract term) written written.interpret rfl

theorem inferredPathBeta_exact {body : Section ambient} (term : ParameterDecorated (.dimension scope) body)
    (written : WrittenPosition scope) :
    (term.pathBeta written).inferredMember = (term.inferredPathRedex written).inferredMember := by
  unfold pathBeta inferredMember
  rw [pull_formation]
  exact (abstractApply_specialization term.read.formation body (computedEndpoints body) (fun _ => rfl) written.interpret).symm

/-- Retain the actual chosen endpoint term. Its type is already exact;
the explicit identity certificate gives it the selected formation. -/
def selectPathEndpoint {body : Section ambient} {ends : Endpoints ambient}
    (endpoints : ∀ side, ParameterDecorated scope (ends side))
    (term : ParameterDecorated (.dimension scope) body) (side : Bool) :
    ParameterDecorated scope (ends side) :=
  .convert (.pull term.read.formation (endpointSite context side)) (FibrantIso.identity _) (endpoints side)

private theorem abstractApply_atEndpoint (form : Derivation _ ambient) (body : Section ambient)
    (ends : Endpoints ambient) (fit : BoundaryMatches body ends)
    (position : Map context Interval) (side : Bool) (selected : position = endpointPosition context side) :
    InferredMember.mk _
      (applyHead (line ends) (abstractAt body ends fit) position) (.pull form (evaluationSite (line ends) position)) =
      InferredMember.mk _ (ends side) (.pull form (endpointSite context side)) := by
  subst position
  apply pulledMember_eq form (DependentPaths.expectedSite (endpoints := ends) (endpointPosition context side))
  exact fun site => DependentPaths.applyHead_endpoint (line ends) (abstractAt body ends fit) side site

theorem declaredPathEndpoint_exact {body : Section ambient} {ends : Endpoints ambient}
    (endpoints : ∀ side, ParameterDecorated scope (ends side))
    (term : ParameterDecorated (.dimension scope) body) (fit : BoundaryMatches body ends)
    (written : WrittenPosition scope) (side : Bool) (selected : Geometry.AtEndpoint written side) :
    (selectPathEndpoint endpoints term side).inferredMember = (declaredPathRedex endpoints term fit written).inferredMember :=
  (abstractApply_atEndpoint term.read.formation body ends fit written.interpret side
    ((Geometry.atEndpoint_iff written side).mp selected)).symm

/-- β and the declared endpoint read back the same section and
formation whenever the actual written position selects that endpoint. -/
theorem declaredPath_overlap {body : Section ambient} {ends : Endpoints ambient}
    (endpoints : ∀ side, ParameterDecorated scope (ends side))
    (term : ParameterDecorated (.dimension scope) body) (fit : BoundaryMatches body ends)
    (written : WrittenPosition scope) (side : Bool) (selected : Geometry.AtEndpoint written side) :
    (term.pathBeta written).inferredMember = (selectPathEndpoint endpoints term side).inferredMember :=
  (declaredPathBeta_exact endpoints term fit written).trans
    (declaredPathEndpoint_exact endpoints term fit written side selected).symm

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.ParameterDecorated
