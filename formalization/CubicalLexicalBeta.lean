import CubicalLexicalSubstitution

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma

open BoundSides (Dimension)

mutual
  /-- Parallel source computation for ordinary and cubical beta.
  Type and wall constructors carry reductions of their subexpressions.
  Typed boundary laws and conversion at a formation are separate. -/
  inductive ParallelType : {n d : Nat} → LexicalType n d → LexicalType n d → Prop
    | name (label : Nat) : ParallelType (.name label) (.name label)
    | pi : ParallelType domain nextDomain → ParallelType codomain nextCodomain →
        ParallelType (.pi domain codomain) (.pi nextDomain nextCodomain)
    | sigma : ParallelType domain nextDomain → ParallelType codomain nextCodomain →
        ParallelType (.sigma domain codomain) (.sigma nextDomain nextCodomain)
    | path : ParallelType family nextFamily → ParallelTerm lower nextLower →
        ParallelTerm upper nextUpper → ParallelType (.path family lower upper) (.path nextFamily nextLower nextUpper)

  inductive ParallelTerm : {n d : Nat} → LexicalTerm n d → LexicalTerm n d → Prop
    | name (label : Nat) : ParallelTerm (.name label) (.name label)
    | variable (index : Fin n) : ParallelTerm (.variable index) (.variable index)
    | lambda : ParallelTerm body nextBody → ParallelTerm (.lambda body) (.lambda nextBody)
    | apply : ParallelTerm function nextFunction → ParallelTerm argument nextArgument →
        ParallelTerm (.apply function argument) (.apply nextFunction nextArgument)
    | pair : ParallelTerm first nextFirst → ParallelTerm second nextSecond →
        ParallelTerm (.pair first second) (.pair nextFirst nextSecond)
    | first : ParallelTerm operand nextOperand → ParallelTerm (.first operand) (.first nextOperand)
    | second : ParallelTerm operand nextOperand → ParallelTerm (.second operand) (.second nextOperand)
    | pathAbstract : ParallelTerm body nextBody → ParallelTerm (.pathAbstract body) (.pathAbstract nextBody)
    | pathApply (position : Dimension d) : ParallelTerm operand nextOperand →
        ParallelTerm (.pathApply operand position) (.pathApply nextOperand position)
    | glue : ParallelTerm base nextBase → ParallelTerm part nextPart →
        ParallelTerm (.glue base part) (.glue nextBase nextPart)
    | unglue : ParallelTerm operand nextOperand → ParallelTerm (.unglue operand) (.unglue nextOperand)
    | annotate : ParallelType type nextType → ParallelTerm operand nextOperand →
        ParallelTerm (.annotate type operand) (.annotate nextType nextOperand)
    | compose : ParallelType family nextFamily → ParallelTerm cap nextCap →
        ParallelWalls walls nextWalls → ParallelTerm (.compose family cap walls) (.compose nextFamily nextCap nextWalls)
    | betaLambda : ParallelTerm body nextBody → ParallelTerm argument nextArgument →
        ParallelTerm (.apply (.lambda body) argument) (nextBody.subst (.singleTerm nextArgument))
    | betaAnnotatedLambda (domain : LexicalType n d) (codomain : LexicalType (n + 1) d) :
        ParallelTerm body nextBody → ParallelTerm argument nextArgument →
        ParallelTerm (.apply (.annotate (.pi domain codomain) (.lambda body)) argument)
          (nextBody.subst (.singleTerm nextArgument))
    | betaFirst : ParallelTerm first nextFirst → ParallelTerm (.first (.pair first second)) nextFirst
    | betaAnnotatedFirst (domain : LexicalType n d) (codomain : LexicalType (n + 1) d) :
        ParallelTerm first nextFirst → ParallelTerm (.first (.annotate (.sigma domain codomain) (.pair first second))) nextFirst
    | betaSecond : ParallelTerm second nextSecond → ParallelTerm (.second (.pair first second)) nextSecond
    | betaAnnotatedSecond (domain : LexicalType n d) (codomain : LexicalType (n + 1) d) :
        ParallelTerm second nextSecond → ParallelTerm (.second (.annotate (.sigma domain codomain) (.pair first second))) nextSecond
    | betaPath (position : Dimension d) : ParallelTerm body nextBody →
        ParallelTerm (.pathApply (.pathAbstract body) position) (nextBody.subst (.singleDimension position))
    | betaAnnotatedPath (family : LexicalType n (d + 1)) (lower upper : LexicalTerm n d) (position : Dimension d) :
        ParallelTerm body nextBody → ParallelTerm (.pathApply (.annotate (.path family lower upper) (.pathAbstract body)) position)
          (nextBody.subst (.singleDimension position))

  inductive ParallelWalls : {n d : Nat} → LexicalWalls n d → LexicalWalls n d → Prop
    | empty : ParallelWalls .empty .empty
    | extend (guard : Dimension d) : ParallelTerm line nextLine → ParallelWalls rest nextRest →
        ParallelWalls (.extend guard line rest) (.extend guard nextLine nextRest)
end

mutual
  protected theorem ParallelType.refl : {n d : Nat} → (type : LexicalType n d) → ParallelType type type
    | _, _, .name label => .name label
    | _, _, .pi domain codomain => .pi (.refl domain) (.refl codomain)
    | _, _, .sigma domain codomain => .sigma (.refl domain) (.refl codomain)
    | _, _, .path family lower upper => .path (.refl family) (.refl lower) (.refl upper)

  protected theorem ParallelTerm.refl : {n d : Nat} → (term : LexicalTerm n d) → ParallelTerm term term
    | _, _, .name label => .name label
    | _, _, .variable index => .variable index
    | _, _, .lambda body => .lambda (.refl body)
    | _, _, .apply function argument => .apply (.refl function) (.refl argument)
    | _, _, .pair first second => .pair (.refl first) (.refl second)
    | _, _, .first operand => .first (.refl operand)
    | _, _, .second operand => .second (.refl operand)
    | _, _, .pathAbstract body => .pathAbstract (.refl body)
    | _, _, .pathApply path position => .pathApply position (.refl path)
    | _, _, .glue base part => .glue (.refl base) (.refl part)
    | _, _, .unglue operand => .unglue (.refl operand)
    | _, _, .annotate type term => .annotate (.refl type) (.refl term)
    | _, _, .compose type cap walls => .compose (.refl type) (.refl cap) (.refl walls)

  protected theorem ParallelWalls.refl : {n d : Nat} → (walls : LexicalWalls n d) → ParallelWalls walls walls
    | _, _, .empty => .empty
    | _, _, .extend guard line rest => .extend guard (.refl line) (.refl rest)
end

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma
