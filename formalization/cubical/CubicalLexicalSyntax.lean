import CubicalParameterExpectedType

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma

open BoundSides (Dimension)

mutual
  /-- Lexical terms and types count ordinary and dimension variables
  separately. Binder bodies are finite syntax, independent of the
  semantic type later chosen for a newly bound variable. -/
  inductive LexicalType : Nat → Nat → Type
    | name (label : Nat) : LexicalType terms dimensions
    | pi (domain : LexicalType terms dimensions) (codomain : LexicalType (terms + 1) dimensions) :
        LexicalType terms dimensions
    | sigma (domain : LexicalType terms dimensions) (codomain : LexicalType (terms + 1) dimensions) :
        LexicalType terms dimensions
    | path (family : LexicalType terms (dimensions + 1)) (lower upper : LexicalTerm terms dimensions) :
        LexicalType terms dimensions

  inductive LexicalTerm : Nat → Nat → Type
    | name (label : Nat) : LexicalTerm terms dimensions
    | variable (index : Fin terms) : LexicalTerm terms dimensions
    | lambda (body : LexicalTerm (terms + 1) dimensions) : LexicalTerm terms dimensions
    | apply (function argument : LexicalTerm terms dimensions) : LexicalTerm terms dimensions
    | pair (first second : LexicalTerm terms dimensions) : LexicalTerm terms dimensions
    | first (term : LexicalTerm terms dimensions) : LexicalTerm terms dimensions
    | second (term : LexicalTerm terms dimensions) : LexicalTerm terms dimensions
    | pathAbstract (body : LexicalTerm terms (dimensions + 1)) : LexicalTerm terms dimensions
    | pathApply (path : LexicalTerm terms dimensions) (position : Dimension dimensions) :
        LexicalTerm terms dimensions
    | glue (base part : LexicalTerm terms dimensions) : LexicalTerm terms dimensions
    | unglue (term : LexicalTerm terms dimensions) : LexicalTerm terms dimensions
    | annotate (type : LexicalType terms dimensions) (term : LexicalTerm terms dimensions) :
        LexicalTerm terms dimensions
    | compose (family : LexicalType terms (dimensions + 1)) (cap : LexicalTerm terms dimensions)
        (walls : LexicalWalls terms dimensions) : LexicalTerm terms dimensions

  /-- Each wall is a whole line at the face named by the written guard.
  The guard itself uses only the earlier dimension variables. -/
  inductive LexicalWalls : Nat → Nat → Type
    | empty : LexicalWalls terms dimensions
    | extend (guard : Dimension dimensions) (line : LexicalTerm terms (dimensions + 1))
        (rest : LexicalWalls terms dimensions) : LexicalWalls terms dimensions
end

mutual
  def LexicalType.weight : LexicalType terms dimensions → Nat
    | .name _ => 1
    | .pi head tail | .sigma head tail => head.weight + tail.weight + 1
    | .path family lower upper => family.weight + lower.weight + upper.weight + 1

  def LexicalTerm.weight : LexicalTerm terms dimensions → Nat
    | .name _ | .variable _ => 1
    | .lambda body | .first body | .second body | .pathAbstract body | .pathApply body _
    | .unglue body => body.weight + 1
    | .apply lhs rhs | .pair lhs rhs | .glue lhs rhs => lhs.weight + rhs.weight + 1
    | .annotate type term => type.weight + term.weight + 1
    | .compose family cap walls => family.weight + cap.weight + walls.weight + 1

  def LexicalWalls.weight : LexicalWalls terms dimensions → Nat
    | .empty => 1
    | .extend _ line rest => line.weight + rest.weight + 1
end

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma
