import CubicalLexicalBeta

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma

open BoundSides (Dimension)

mutual
  /-- Develop all beta redexes already present in the original syntax.
  Each body is developed before performing the principal substitution. -/
  def LexicalType.develop : {n d : Nat} → LexicalType n d → LexicalType n d
    | _, _, .name label => .name label
    | _, _, .pi domain codomain => .pi domain.develop codomain.develop
    | _, _, .sigma domain codomain => .sigma domain.develop codomain.develop
    | _, _, .path family lower upper => .path family.develop lower.develop upper.develop

  def LexicalTerm.develop : {n d : Nat} → LexicalTerm n d → LexicalTerm n d
    | _, _, .name label => .name label
    | _, _, .variable index => .variable index
    | _, _, .lambda body => .lambda body.develop
    | _, _, .apply function argument =>
      match function with
      | .lambda body => body.develop.subst (.singleTerm argument.develop)
      | .annotate (.pi _ _) (.lambda body) => body.develop.subst (.singleTerm argument.develop)
      | other => .apply other.develop argument.develop
    | _, _, .pair first second => .pair first.develop second.develop
    | _, _, .first operand =>
      match operand with
      | .pair first _ => first.develop
      | .annotate (.sigma _ _) (.pair first _) => first.develop
      | other => .first other.develop
    | _, _, .second operand =>
      match operand with
      | .pair _ second => second.develop
      | .annotate (.sigma _ _) (.pair _ second) => second.develop
      | other => .second other.develop
    | _, _, .pathAbstract body => .pathAbstract body.develop
    | _, _, .pathApply path position =>
      match path with
      | .pathAbstract body => body.develop.subst (.singleDimension position)
      | .annotate (.path _ _ _) (.pathAbstract body) => body.develop.subst (.singleDimension position)
      | other => .pathApply other.develop position
    | _, _, .glue whole part => .glue whole.develop part.develop
    | _, _, .unglue operand => .unglue operand.develop
    | _, _, .annotate type operand => .annotate type.develop operand.develop
    | _, _, .compose family cap walls => .compose family.develop cap.develop walls.develop

  def LexicalWalls.develop : {n d : Nat} → LexicalWalls n d → LexicalWalls n d
    | _, _, .empty => .empty
    | _, _, .extend guard line rest => .extend guard line.develop rest.develop
end

namespace LexicalTerm

def lambdaBody : LexicalTerm n d → Option (LexicalTerm (n + 1) d)
  | .lambda body | .annotate (.pi _ _) (.lambda body) => some body
  | _ => none

def pairFields : LexicalTerm n d → Option (LexicalTerm n d × LexicalTerm n d)
  | .pair leftField rightField | .annotate (.sigma _ _) (.pair leftField rightField) => some (leftField, rightField)
  | _ => none

def pathBody : LexicalTerm n d → Option (LexicalTerm n (d + 1))
  | .pathAbstract body | .annotate (.path _ _ _) (.pathAbstract body) => some body
  | _ => none

theorem develop_apply (function argument : LexicalTerm n d) :
    (.apply function argument : LexicalTerm n d).develop =
      match function.lambdaBody with
      | some body => body.develop.subst (.singleTerm argument.develop)
      | none => .apply function.develop argument.develop := by
  cases function <;> try rfl
  case annotate type term =>
    cases type <;> cases term <;> rfl

theorem develop_first (argument : LexicalTerm n d) :
    (.first argument : LexicalTerm n d).develop =
      match argument.pairFields with
      | some (leftField, _) => leftField.develop
      | none => .first argument.develop := by
  cases argument <;> try rfl
  case annotate type term =>
    cases type <;> cases term <;> rfl

theorem develop_second (argument : LexicalTerm n d) :
    (.second argument : LexicalTerm n d).develop =
      match argument.pairFields with
      | some (_, rightField) => rightField.develop
      | none => .second argument.develop := by
  cases argument <;> try rfl
  case annotate type term =>
    cases type <;> cases term <;> rfl

theorem develop_pathApply (argument : LexicalTerm n d) (position : Dimension d) :
    (.pathApply argument position : LexicalTerm n d).develop =
      match argument.pathBody with
      | some body => body.develop.subst (.singleDimension position)
      | none => .pathApply argument.develop position := by
  cases argument <;> try rfl
  case annotate type term =>
    cases type <;> cases term <;> rfl

theorem develop_lambdaBody {term : LexicalTerm n d} {body : LexicalTerm (n + 1) d}
    (found : term.lambdaBody = some body) : term.develop.lambdaBody = some body.develop := by
  cases term
  case annotate type term =>
    cases type <;> cases term <;> simp_all [lambdaBody, LexicalTerm.develop, LexicalType.develop]
  all_goals simp_all [lambdaBody, LexicalTerm.develop]

theorem develop_pairFields {term leftField rightField : LexicalTerm n d}
    (found : term.pairFields = some (leftField, rightField)) : term.develop.pairFields = some (leftField.develop, rightField.develop) := by
  cases term
  case annotate type term =>
    cases type <;> cases term <;> simp_all [pairFields, LexicalTerm.develop, LexicalType.develop]
  all_goals simp_all [pairFields, LexicalTerm.develop]

theorem develop_pathBody {term : LexicalTerm n d} {body : LexicalTerm n (d + 1)}
    (found : term.pathBody = some body) : term.develop.pathBody = some body.develop := by
  cases term
  case annotate type term =>
    cases type <;> cases term <;> simp_all [pathBody, LexicalTerm.develop, LexicalType.develop]
  all_goals simp_all [pathBody, LexicalTerm.develop]

end LexicalTerm

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma
