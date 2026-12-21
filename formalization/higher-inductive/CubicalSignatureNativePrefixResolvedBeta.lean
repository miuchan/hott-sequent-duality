import CubicalSignatureNativePrefixFillerArities
import CubicalSignatureNativePrefixIdentityInputs

namespace NatCubical.Glue.Sections.SignatureNativePrefixResolvedBeta

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape Morphism)
open SignatureNativePrefixArityLimits (constantMorphism endpointMorphism pathMorphism lift)
open SignatureNativePrefixIdentityInputs (identityArity prescribed observed)
open SignatureNativePrefixFillerArities
  (fillers argument upper reversedFill reversedFill_false reversedFill_true reversedFill_base upper_over argumentUniform)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)
open BrownDenominators (UniformFillers)

universe u x y

noncomputable section

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  {S V Q : Shape P} (over : Morphism V Q) (refl : Morphism S Q)
  (method : Morphism S V) (methodOver : method.thenMap over = refl)

private abbrev trace := refl.thenMap (constantMorphism Q)

private theorem trace_at (side : Bool) :
    (trace refl).thenMap (endpointMorphism Q side) = refl :=
  Morphism.ext (funext fun X => Map.equal_of_apply_eq fun point =>
    restrict_weaken_close (Q.space X) ((refl.map X).apply point) side)

include methodOver in
private theorem starts : method.thenMap over = (trace refl).thenMap (endpointMorphism Q false) :=
  methodOver.trans (trace_at refl false).symm

/-- The reflexive argument retains all actual fillers over its constant trace. -/
abbrev Resolved := fillers over method (trace refl) (starts over refl method methodOver)

abbrev oldArgument : Morphism (Resolved over refl method methodOver) S :=
  argument over method (trace refl) (starts over refl method methodOver)

/-- The declared result index is the actual reflexive argument of that filler. -/
def index : Morphism (Resolved over refl method methodOver) Q :=
  (oldArgument over refl method methodOver).thenMap refl

abbrev jValue : Morphism (Resolved over refl method methodOver) V :=
  upper over method (trace refl) (starts over refl method methodOver)

abbrev methodValue : Morphism (Resolved over refl method methodOver) V :=
  (oldArgument over refl method methodOver).thenMap method

def ends : Bool → Morphism (Resolved over refl method methodOver) V
  | false => jValue over refl method methodOver
  | true => methodValue over refl method methodOver

theorem ends_over (side : Bool) :
    (ends over refl method methodOver side).thenMap over = index over refl method methodOver := by
  cases side
  · exact (upper_over over method (trace refl) (starts over refl method methodOver)).trans
      (congrArg (oldArgument over refl method methodOver).thenMap (trace_at refl true))
  · exact congrArg (oldArgument over refl method methodOver).thenMap methodOver

abbrev wholeBeta := reversedFill over method (trace refl) (starts over refl method methodOver)

theorem wholeBeta_face (side : Bool) :
    (wholeBeta over refl method methodOver).thenMap (endpointMorphism V side) = ends over refl method methodOver side := by
  cases side
  · exact reversedFill_false over method (trace refl) (starts over refl method methodOver)
  · exact reversedFill_true over method (trace refl) (starts over refl method methodOver)

/-- The reversed filler stays at the original reflexive index on its
    complete interior, not merely at the signed endpoints. -/
theorem wholeBeta_index :
    (wholeBeta over refl method methodOver).thenMap (pathMorphism over) =
      (index over refl method methodOver).thenMap (constantMorphism Q) := by
  refine (reversedFill_base over method (trace refl) (starts over refl method methodOver)).trans ?_
  apply Morphism.ext
  funext X
  apply Map.equal_of_apply_eq
  intro d point
  let parameter := ((index over refl method methodOver).map X).apply point
  change (Q.space X).restrict ((Q.space X).restrict parameter CubeSub.weaken) (reverseLineSub d) =
    (Q.space X).restrict parameter CubeSub.weaken
  exact ((Q.space X).compose parameter CubeSub.weaken (reverseLineSub d)).trans
    (congrArg ((Q.space X).restrict parameter) (reverseLine_weaken d))

private abbrev atIndex := index over refl method methodOver
private abbrev atEnds := ends over refl method methodOver
private abbrev betaLine := wholeBeta over refl method methodOver

private theorem fits (X : C.Obj) :
    ((Morphism.id (Resolved over refl method methodOver)).map X).thenMap ((prescribed
      (atIndex over refl method methodOver) (atEnds over refl method methodOver)).map X) =
      ((betaLine over refl method methodOver).map X).thenMap ((observed over).map X) := by
  apply Map.equal_of_apply_eq
  intro d point
  funext request
  cases request with
  | endpoint side =>
    exact (congrArg (fun (map : Morphism (Resolved over refl method methodOver) V) => (map.map X).apply point)
      (wholeBeta_face over refl method methodOver side)).symm
  | index =>
    exact (congrArg (fun (map : Morphism (Resolved over refl method methodOver)
      (SignatureNativePrefixArityLimits.pathShape Q)) => (map.map X).apply point)
      (wholeBeta_index over refl method methodOver)).symm

/-- The resolved beta proof is itself an evaluated term of the native
    member identity, with the actual resolved J as its lower member. -/
def beta : Morphism (Resolved over refl method methodOver)
    (identityArity over (atIndex over refl method methodOver) (atEnds over refl method methodOver)) :=
  lift (prescribed (atIndex over refl method methodOver) (atEnds over refl method methodOver)) (observed over)
    (Morphism.id _) (betaLine over refl method methodOver) (fits over refl method methodOver)

theorem beta_parameter :
    (beta over refl method methodOver).thenMap
      (SignatureNativePrefixIdentityInputs.parameter over (atIndex over refl method methodOver)
        (atEnds over refl method methodOver)) = Morphism.id _ :=
  Morphism.ext (funext fun _ => Map.equal_of_apply_eq fun _ => rfl)

theorem beta_whole :
    (beta over refl method methodOver).thenMap
      (SignatureNativePrefixIdentityInputs.line over (atIndex over refl method methodOver)
        (atEnds over refl method methodOver)) = wholeBeta over refl method methodOver :=
  Morphism.ext (funext fun _ => Map.equal_of_apply_eq fun _ => rfl)

def oldArgumentUniform (X : C.Obj) (kan : Kan Cofibrations.original (over.map X)) :
    UniformFillers (over := (oldArgument over refl method methodOver).map X) Cofibrations.original :=
  argumentUniform over method (trace refl) (starts over refl method methodOver) X kan

end
end NatCubical.Glue.Sections.SignatureNativePrefixResolvedBeta
