import CubicalSignatureNativeSquareBoundaryChart
import CubicalSignatureNativeSquareBoundaryTime
import CubicalSignatureNativePathLiftSpans

namespace NatCubical.Glue.Sections.SignatureNativeTorusCells.SquareMappingSpans

open BoundSides (CubeSub)
open SquareAxes (closeJ dropBoth)
open ConstructorIdentityIntegration (NamedLine)
open SignatureIdentityCompiler (Context)
open SignatureNativeGuardedCellCorners (Goal corner)
open SignatureNativeTorusSquareCubeChart (name read read_name name_read)
open SquareBoundaryChart (face goal goal_change_with corner_name_iff)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownDenominators
  (UniformFillers ContractedFibres)

universe u

noncomputable section

variable {P family context : Context.{u}} {over : Map family context} {base : Map P context}

/-- Boundary data on every exterior parameter, with all four edges
    preserved by the actual exterior substitutions. -/
structure BoundaryFamily (over : Map family context) (base : Map P context) where
  chart : ∀ {d}, (parameter : P.At d) → Boundary over (base.apply parameter)
  natural : ∀ {d e} (parameter : P.At d) (sub : CubeSub d e),
    HEq ((chart parameter).pull sub) (chart (P.restrict parameter sub))

private theorem k_of_heq {d : Nat} {first next : context.At d} {a : Boundary over first} {b : Boundary over next}
    (baseEq : first = next) (same : HEq a b) (side : Bool) : a.k side = b.k side := by
  subst next
  exact congrArg (fun boundary => boundary.k side) (eq_of_heq same)

private theorem j_of_heq {d : Nat} {first next : context.At d} {a : Boundary over first} {b : Boundary over next}
    (baseEq : first = next) (same : HEq a b) (side : Bool) : a.j side = b.j side := by
  subst next
  exact congrArg (fun boundary => boundary.j side) (eq_of_heq same)

namespace BoundaryFamily

variable (edges : BoundaryFamily over base)

def request : Map P (Goal face over) where
  apply parameter := goal (edges.chart parameter)
  natural parameter sub :=
    goal_change_with (edges.chart parameter) sub (base.natural parameter sub) (edges.chart (P.restrict parameter sub))
      (k_of_heq (base.natural parameter sub) (edges.natural parameter sub))
      (j_of_heq (base.natural parameter sub) (edges.natural parameter sub))

/-- A witness is a full map from the square in the actual fibre of the
    guarded mapping corner over the original exterior parameter. -/
abbrev Witnesses := (corner face over).pullback edges.request

structure Square {d : Nat} (parameter : P.At d) where
  value : family.At ((d+1)+1)
  atBase : over.apply value = context.restrict (base.apply parameter) (dropBoth d)
  k : ∀ k, family.restrict value (CubeSub.close k) = (edges.chart parameter).k k
  j : ∀ j, family.restrict value (closeJ d j) = (edges.chart parameter).j j

theorem Square.ext {d : Nat} {parameter : P.At d} {first next : edges.Square parameter}
    (same : first.value = next.value) : first = next := by
  cases first
  cases next
  cases same
  rfl

def nameSquare {d : Nat} {parameter : P.At d} (square : edges.Square parameter) : edges.Witnesses.At d :=
  ⟨(parameter, name family square.value), (corner_name_iff (edges.chart parameter) square.value).mpr
    ⟨square.atBase, square.k, square.j⟩⟩

def readSquare {d : Nat} (witness : edges.Witnesses.At d) : edges.Square witness.val.1 :=
  let scalar := read family witness.val.2
  let found := (corner_name_iff (edges.chart witness.val.1) scalar).mp
    ((congrArg (corner face over).apply (name_read family witness.val.2)).trans witness.property)
  ⟨scalar, found.1, found.2.1, found.2.2⟩

theorem read_nameSquare {d : Nat} {parameter : P.At d} (square : edges.Square parameter) :
    edges.readSquare (edges.nameSquare square) = square := Square.ext edges (read_name family square.value)

theorem name_readSquare {d : Nat} (witness : edges.Witnesses.At d) : edges.nameSquare (edges.readSquare witness) = witness :=
  Subtype.ext (Prod.ext rfl (name_read family witness.val.2))

end BoundaryFamily

/-- A motion keeps the whole original index and the exact four corner
    trajectories on all parameter probes. -/
structure Motion (before after : BoundaryFamily over base) where
  chart : ∀ {d} (parameter : P.At d), BoundaryMotion (before.chart parameter) (after.chart parameter)
  natural : ∀ {d e} (parameter : P.At d) (sub : CubeSub d e),
    HEq ((chart parameter).atTime.pull sub.lift) (chart (P.restrict parameter sub)).atTime

namespace Motion

variable {before after : BoundaryFamily over base} (motion : Motion before after)

def requestLine : NamedLine P (Goal face over) where
  value parameter := goal (motion.chart parameter).atTime
  natural parameter sub :=
    let baseEq := (restrict_weaken_lift context (base.apply parameter) sub).trans
      (congrArg (fun site => context.restrict site CubeSub.weaken) (base.natural parameter sub))
    goal_change_with (motion.chart parameter).atTime sub.lift baseEq
      (motion.chart (P.restrict parameter sub)).atTime
      (k_of_heq baseEq (motion.natural parameter sub)) (j_of_heq baseEq (motion.natural parameter sub))
  endpoint side := if side then after.request else before.request
  end_at parameter side := by
    cases side
    · exact goal_change_with (motion.chart parameter).atTime (CubeSub.close false)
        (restrict_weaken_close context (base.apply parameter) false) (before.chart parameter)
        (fun edge => (motion.chart parameter).atTime_k_end edge false)
        (fun edge => (motion.chart parameter).atTime_j_end edge false)
    · exact goal_change_with (motion.chart parameter).atTime (CubeSub.close true)
        (restrict_weaken_close context (base.apply parameter) true) (after.chart parameter)
        (fun edge => (motion.chart parameter).atTime_k_end edge true)
        (fun edge => (motion.chart parameter).atTime_j_end edge true)

/-- The intermediate presheaf retains a full square for the whole
    boundary motion, rather than just its two endpoint witnesses. -/
abbrev Witnesses := SignatureNativePathLiftSpans.Lifts (corner face over) motion.requestLine

abbrev start : Map motion.Witnesses before.Witnesses :=
  SignatureNativePathLiftSpans.atEnd (corner face over) motion.requestLine false

abbrev finish : Map motion.Witnesses after.Witnesses :=
  SignatureNativePathLiftSpans.atEnd (corner face over) motion.requestLine true

private def cornerKan (kan : Kan Cofibrations.original over) :=
  SignatureNativeGuardedCellCornerKan.kan face over kan

/-- Both legs have actual fibrewise cubical contractions and therefore
    preserve all higher mapping-space information. -/
def start_contract (kan : Kan Cofibrations.original over) : ContractedFibres motion.start :=
  SignatureNativePathLiftSpans.contracted_ends (corner face over) motion.requestLine (cornerKan kan) false

def finish_contract (kan : Kan Cofibrations.original over) : ContractedFibres motion.finish :=
  SignatureNativePathLiftSpans.contracted_ends (corner face over) motion.requestLine (cornerKan kan) true

open SignatureNativePrefixTestArities (Tests)
open SignatureNativePrefixSliceTestHomotopies (Laws)

theorem weak_legs {test : Tests.{u}} (laws : Laws test) (kan : Kan Cofibrations.original over) :
    test.weak motion.start ∧ test.weak motion.finish :=
  ⟨SignatureNativePathLiftSpans.chosen_weak_ends (corner face over) motion.requestLine laws (cornerKan kan) false,
    SignatureNativePathLiftSpans.chosen_weak_ends (corner face over) motion.requestLine laws (cornerKan kan) true⟩

variable {Q : Context.{u}} (change : Map Q P)

abbrev along := motion.requestLine.substitute change

/-- Over every named change of parameters the entire lifted witness
    still gives weak maps to both actual reindexed endpoint fibres. -/
theorem weak_legs_along {test : Tests.{u}} (laws : Laws test) (kan : Kan Cofibrations.original over) :
    test.weak (SignatureNativePathLiftSpans.atEnd (corner face over) (motion.along change) false) ∧
    test.weak (SignatureNativePathLiftSpans.atEnd (corner face over) (motion.along change) true) :=
  ⟨SignatureNativePathLiftSpans.chosen_weak_ends (corner face over) (motion.along change) laws (cornerKan kan) false,
    SignatureNativePathLiftSpans.chosen_weak_ends (corner face over) (motion.along change) laws (cornerKan kan) true⟩

end Motion
end
end NatCubical.Glue.Sections.SignatureNativeTorusCells.SquareMappingSpans
