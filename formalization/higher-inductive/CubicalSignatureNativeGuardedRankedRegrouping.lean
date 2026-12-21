import CubicalSignatureNativeGuardedRankedRules
import CubicalSignatureNativeTorusSquareCubeChart
import CubicalSignatureNativeSmallAttachmentRoofRealizationComparison

namespace NatCubical.Glue.Sections.SignatureNativeGuardedRankedRegrouping

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixGuardedEndpoints (Rule Model Arrow category)
open SignatureNativeGuardedRankedRules (arity ruleAt constant constantArrow)
open SignatureNativeGuardedChoiceProjection (Strict includeStrict evaluate includeStrict_evaluate evaluate_includeStrict_zero)
open SignatureNativeSmallAttachmentRoofRealizationComparison (NerveEquivalence)
open SignatureAlgebraMapCubes (Parameters)
open SignatureNativeUniverseCotensors (exterior clocks)
open SignatureNativeTorusSquareCubeChart (fuse fuse_restrict fuse_tick fuse_exterior fuse_split)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open CubicalMaps (Iso)
open RoofLocalization (Functor)
open RoofNerves
open OperationalHypercovers (Cocycle)
open SignatureGraphRoofPostcomparison (render)

universe u

noncomputable section

section Clocks

variable (A : Context.{u}) (n m : Nat)

private def combine : Map (Parameters (Parameters A n) m) (Parameters A (n+m)) where
  apply point := (point.1.1, fuse point.2 point.1.2)
  natural point sub := Prod.ext rfl (fuse_restrict point.2 point.1.2 sub)

private def separate : Map (Parameters A (n+m)) (Parameters (Parameters A n) m) where
  apply point := ((point.1, (cubeMap (clocks n m)).apply point.2), (cubeMap (exterior n m)).apply point.2)
  natural point sub := Prod.ext
    (Prod.ext rfl ((cubeMap (clocks n m)).natural point.2 sub)) ((cubeMap (exterior n m)).natural point.2 sub)

/-- Regroup adjacent exterior clock blocks without changing their
    cube substitutions or the original arity coordinates. -/
def clocksIso : Iso (Parameters (Parameters A n) m) (Parameters A (n+m)) where
  forward := combine A n m
  backward := separate A n m
  backward_forward point := Prod.ext (Prod.ext rfl (fuse_exterior point.2 point.1.2)) (fuse_tick point.2 point.1.2)
  forward_backward point := Prod.ext rfl (fuse_split point.2)

end Clocks

variable {B : Context.{u}} {old : Prefix B} {D : Shape old.paths} {entry : Endpoint D} {motion : Motions entry}
  (rule : Rule entry motion) (n m : Nat)

abbrev flat := ruleAt rule (n+m)
abbrev nested := ruleAt (ruleAt rule n) m

private abbrev fold (X : old.models.Obj) := (clocksIso (rule.input.space X) n m).forward
private abbrev unfoldClock (X : old.models.Obj) := (clocksIso (rule.input.space X) n m).backward

private def foldGuard (X : old.models.Obj) : Map ((nested rule n m).guard.space X) ((flat rule n m).guard.space X) :=
  ⟨fun point => ⟨(fold rule n m X).apply point.val, point.property⟩,
    fun point sub => Subtype.ext ((fold rule n m X).natural point.val sub)⟩

private def unfoldGuard (X : old.models.Obj) : Map ((flat rule n m).guard.space X) ((nested rule n m).guard.space X) :=
  ⟨fun point => ⟨(unfoldClock rule n m X).apply point.val, point.property⟩,
    fun point sub => Subtype.ext ((unfoldClock rule n m X).natural point.val sub)⟩

/-- Regroup the entire chosen field, using the same result family and
    the same originally prescribed guarded values. -/
def toNested (X : Model (flat rule n m)) : Model (nested rule n m) where
  old := X.old
  value := (fold rule n m X.old).thenMap X.value
  over := congrArg (fold rule n m X.old).thenMap X.over
  onBoundary := congrArg (foldGuard rule n m X.old).thenMap X.onBoundary

def toFlat (X : Model (nested rule n m)) : Model (flat rule n m) where
  old := X.old
  value := (unfoldClock rule n m X.old).thenMap X.value
  over := congrArg (unfoldClock rule n m X.old).thenMap X.over
  onBoundary := congrArg (unfoldGuard rule n m X.old).thenMap X.onBoundary

def toNestedFunctor : Functor (category (flat rule n m)) (category (nested rule n m)) where
  obj := toNested rule n m
  map f := ⟨f.old, congrArg (fold rule n m _).thenMap f.preserves⟩
  map_id _ := Arrow.ext rfl
  map_comp _ _ := Arrow.ext rfl

def toFlatFunctor : Functor (category (nested rule n m)) (category (flat rule n m)) where
  obj := toFlat rule n m
  map f := ⟨f.old, congrArg (unfoldClock rule n m _).thenMap f.preserves⟩
  map_id _ := Arrow.ext rfl
  map_comp _ _ := Arrow.ext rfl

private theorem sameModel {R : Rule entry motion} {S T : Model R}
    (old_eq : S.old = T.old) (value_eq : HEq S.value T.value) : S = T := by
  cases S
  cases T
  cases old_eq
  cases value_eq
  rfl

theorem flat_nested (X : Model (flat rule n m)) : toFlat rule n m (toNested rule n m X) = X :=
  sameModel rfl (heq_of_eq (Map.equal_of_apply_eq fun point =>
    congrArg X.value.apply ((clocksIso (rule.input.space X.old) n m).forward_backward point)))

theorem nested_flat (X : Model (nested rule n m)) : toNested rule n m (toFlat rule n m X) = X :=
  sameModel rfl (heq_of_eq (Map.equal_of_apply_eq fun point =>
    congrArg X.value.apply ((clocksIso (rule.input.space X.old) n m).backward_forward point)))

private theorem sameArrow {R : Rule entry motion} {S T S' T' : Model R}
    (source : S = S') (target : T = T') {f : Arrow S T} {g : Arrow S' T'} (over : HEq f.old g.old) : HEq f g := by
  cases source
  cases target
  exact heq_of_eq (Arrow.ext (eq_of_heq over))

theorem flat_nested_functor : (toNestedFunctor rule n m).comp (toFlatFunctor rule n m) =
    Nerve.identity (category (flat rule n m)) :=
  Functor.ext_pointwise (flat_nested rule n m) fun {S T} _ =>
    sameArrow (flat_nested rule n m S) (flat_nested rule n m T) HEq.rfl

theorem nested_flat_functor : (toFlatFunctor rule n m).comp (toNestedFunctor rule n m) =
    Nerve.identity (category (nested rule n m)) :=
  Functor.ext_pointwise (nested_flat rule n m) fun {S T} _ =>
    sameArrow (nested_flat rule n m S) (nested_flat rule n m T) HEq.rfl

/-- Constant chosen endpoint fields are the same after regrouping. -/
theorem constant_nested (S : Model rule) : toNested rule n m (constant rule (n+m) S) =
    constant (ruleAt rule n) m (constant rule n S) := rfl

theorem constant_flat (S : Model rule) : toFlat rule n m (constant (ruleAt rule n) m (constant rule n S)) =
    constant rule (n+m) S := rfl

private abbrev marks {R : Rule entry motion} {X Y : Model R} (f : Arrow X Y) := old.Marked f.old

/-- Every original marked roof and strict refinement over a block of
    exterior cubes can be read over the same cubes added in succession. -/
def roofsToNested (X Y : Model rule) : Functor (Strict (constant rule (n+m) X) (constant rule (n+m) Y))
    (Strict (constant (ruleAt rule n) m (constant rule n X)) (constant (ruleAt rule n) m (constant rule n Y))) :=
  render (toNestedFunctor rule n m) marks marks (fun _ mark => mark) (constant rule (n+m) X) (constant rule (n+m) Y)

def roofsToFlat (X Y : Model rule) : Functor
    (Strict (constant (ruleAt rule n) m (constant rule n X)) (constant (ruleAt rule n) m (constant rule n Y)))
    (Strict (constant rule (n+m) X) (constant rule (n+m) Y)) :=
  render (toFlatFunctor rule n m) marks marks (fun _ mark => mark)
    (constant (ruleAt rule n) m (constant rule n X)) (constant (ruleAt rule n) m (constant rule n Y))

private theorem sameRoof {R : Rule entry motion} {X Y : Model R} {first next : Strict X Y |>.Obj}
    (apex : first.apex = next.apex) (left : HEq first.left next.left) (right : HEq first.right next.right) : first = next := by
  cases first
  cases next
  cases apex
  cases left
  cases right
  rfl

private theorem sameRefinement {R : Rule entry motion} {X Y : Model R}
    {first next first' next' : Strict X Y |>.Obj} (start : first = first') (finish : next = next')
    {a : (Strict X Y).Hom first next} {b : (Strict X Y).Hom first' next'} (old_eq : HEq a.value.old b.value.old) :
    HEq a b := by
  cases start
  cases finish
  exact heq_of_eq (Cocycle.Refinement.ext (D := category R) (fun {_ _} f => old.Marked f.old)
    (Arrow.ext (eq_of_heq old_eq)))

private theorem sameFlatRoof {X Y : Model rule} (roof : (Strict (constant rule (n+m) X) (constant rule (n+m) Y)).Obj) :
    (roofsToFlat rule n m X Y).obj ((roofsToNested rule n m X Y).obj roof) = roof :=
  sameRoof (flat_nested rule n m roof.apex)
    (sameArrow (flat_nested rule n m roof.apex) rfl HEq.rfl)
    (sameArrow (flat_nested rule n m roof.apex) rfl HEq.rfl)

private theorem sameNestedRoof {X Y : Model rule}
    (roof : (Strict (constant (ruleAt rule n) m (constant rule n X)) (constant (ruleAt rule n) m (constant rule n Y))).Obj) :
    (roofsToNested rule n m X Y).obj ((roofsToFlat rule n m X Y).obj roof) = roof :=
  sameRoof (nested_flat rule n m roof.apex)
    (sameArrow (nested_flat rule n m roof.apex) rfl HEq.rfl)
    (sameArrow (nested_flat rule n m roof.apex) rfl HEq.rfl)

theorem roofs_flat_nested (X Y : Model rule) : (roofsToNested rule n m X Y).comp (roofsToFlat rule n m X Y) =
    Nerve.identity (Strict (constant rule (n+m) X) (constant rule (n+m) Y)) :=
  Functor.ext_pointwise (sameFlatRoof rule n m) fun {first next} _ =>
    sameRefinement (sameFlatRoof rule n m first) (sameFlatRoof rule n m next) HEq.rfl

theorem roofs_nested_flat (X Y : Model rule) : (roofsToFlat rule n m X Y).comp (roofsToNested rule n m X Y) =
    Nerve.identity (Strict (constant (ruleAt rule n) m (constant rule n X)) (constant (ruleAt rule n) m (constant rule n Y))) :=
  Functor.ext_pointwise (sameNestedRoof rule n m) fun {first next} _ =>
    sameRefinement (sameNestedRoof rule n m first) (sameNestedRoof rule n m next) HEq.rfl

private def constantModels (rank : Nat) : Functor (category rule) (category (ruleAt rule rank)) where
  obj := constant rule rank
  map := constantArrow rule rank
  map_id _ := Arrow.ext rfl
  map_comp _ _ := Arrow.ext rfl

def constantRoofs (rank : Nat) (X Y : Model rule) : Functor (Strict X Y)
    (Strict (constant rule rank X) (constant rule rank Y)) :=
  render (constantModels rule rank) marks marks (fun _ mark => mark) X Y

/-- Adding one or more constant clocks in succession gives the very
    same functor on original roof simplices as adding their total rank. -/
theorem constantRoofs_add (X Y : Model rule) :
    (constantRoofs rule (n+m) X Y).comp (roofsToNested rule n m X Y) =
      (constantRoofs rule n X Y).comp (constantRoofs (ruleAt rule n) m (constant rule n X) (constant rule n Y)) :=
  Functor.ext_pointwise (fun _ => rfl) (fun _ => HEq.rfl)

def flattening (X Y : Model rule) : NerveEquivalence (roofsToFlat rule n m X Y) where
  back := roofsToNested rule n m X Y
  before := (roofs_nested_flat rule n m X Y).symm ▸ .refl _
  after := (roofs_flat_nested rule n m X Y).symm ▸ .refl _

/-- The actual constant comparison for the sum of clock blocks follows
    from the corresponding comparisons for the two successive blocks. -/
def compareBlocks (X Y : Model rule) (first : NerveEquivalence (constantRoofs rule n X Y))
    (second : NerveEquivalence (constantRoofs (ruleAt rule n) m (constant rule n X) (constant rule n Y))) :
    NerveEquivalence (constantRoofs rule (n+m) X Y) := by
  have exactCompare : ((constantRoofs rule n X Y).comp
      (constantRoofs (ruleAt rule n) m (constant rule n X) (constant rule n Y))).comp
      (roofsToFlat rule n m X Y) = constantRoofs rule (n+m) X Y := by
    rw [← constantRoofs_add]
    change (constantRoofs rule (n+m) X Y).comp
      ((roofsToNested rule n m X Y).comp (roofsToFlat rule n m X Y)) = _
    rw [roofs_flat_nested]
    rfl
  exact exactCompare ▸ ((first.comp second).comp (flattening rule n m X Y))

variable (X Y : Model rule)

/-- The clocked-rule constant functor is the original ranked inclusion
    followed by its exact whole-cube chart. -/
theorem includeStrict_realize (rank : Nat) : ((includeStrict X Y).atRank rank).comp
    (SignatureNativeGuardedRankedRules.realize (rank := rank) X Y) = constantRoofs rule rank X Y :=
  Functor.ext_pointwise (fun _ => rfl) (fun _ => HEq.rfl)

private def interpretation (rank : Nat) : NerveEquivalence (SignatureNativeGuardedRankedRules.interpret (rank := rank) X Y) where
  back := SignatureNativeGuardedRankedRules.realize X Y
  before := (SignatureNativeGuardedRankedRules.interpret_realize X Y).symm ▸ .refl _
  after := (SignatureNativeGuardedRankedRules.realize_interpret X Y).symm ▸ .refl _

private def fromStrict (rank : Nat) (hyp : NerveEquivalence (constantRoofs rule rank X Y)) :
    NerveEquivalence ((includeStrict X Y).atRank rank) := by
  have reads : (constantRoofs rule rank X Y).comp (SignatureNativeGuardedRankedRules.interpret X Y) =
      (includeStrict X Y).atRank rank := by
    rw [← includeStrict_realize]
    change ((includeStrict X Y).atRank rank).comp
      ((SignatureNativeGuardedRankedRules.realize X Y).comp (SignatureNativeGuardedRankedRules.interpret X Y)) = _
    rw [SignatureNativeGuardedRankedRules.realize_interpret]
    rfl
  exact reads ▸ (hyp.comp (interpretation rule X Y rank))

section OneClock

variable (one : NerveEquivalence (constantRoofs rule 1 X Y))
  (successive : ∀ n, NerveEquivalence (constantRoofs (ruleAt rule (n+1)) 1
    (constant rule (n+1) X) (constant rule (n+1) Y)))

private def positive : ∀ n, NerveEquivalence (constantRoofs rule (n+1) X Y)
  | 0 => one
  | n+1 => compareBlocks rule (n+1) 1 X Y (positive n) (successive n)

/-- A one-clock roof comparison for the original and successive
    clocked rules suffices for the canonical inclusion at every rank. -/
def allRanks : ∀ rank, NerveEquivalence ((includeStrict X Y).atRank rank)
  | 0 => ⟨evaluate X Y (BoundSides.CubeSub.identity : BoundSides.CubeSub 0 0),
      (includeStrict_evaluate X Y BoundSides.CubeSub.identity).symm ▸ .refl _,
      (evaluate_includeStrict_zero X Y).symm ▸ .refl _⟩
  | n+1 => fromStrict rule X Y (n+1) (positive rule X Y one successive n)

end OneClock

end
end NatCubical.Glue.Sections.SignatureNativeGuardedRankedRegrouping
