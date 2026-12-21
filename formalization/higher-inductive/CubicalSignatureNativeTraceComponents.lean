import CubicalSignatureNativeFieldTraceAssociativity
import CubicalSignatureNativeFieldTraceLeftUnit
import CubicalSignatureNativeFieldTraceRightUnit
import CubicalSignatureGuardedSaturatedEquivalences

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.GuardedSaturatedEquivalences.GeneralizedCubes

open BoundSides (CubeSub)
open SignatureNativeFieldCubes (pairPresheaves)

universe u

variable {A B : Presheaf.{u+2}} {d : Nat}

private def fixedPath (A : Presheaf.{u+2}) (cube : A.At d) : Path cube cube :=
  ⟨A.restrict cube CubeSub.weaken, restrict_weaken_close A cube false, restrict_weaken_close A cube true⟩

private def pairPath {a a' : A.At d} {b b' : B.At d} (left : Path a a') (right : Path b b') :
    Path (A := pairPresheaves A B) (a,b) (a',b') :=
  ⟨(left.line, right.line), Prod.ext left.lower right.lower, Prod.ext left.upper right.upper⟩

private def firstZigzag (b : B.At d) : ∀ {a a' : A.At d}, Zigzag a a' → Zigzag (A := pairPresheaves A B) (a,b) (a',b)
  | _, _, .refl cube => Zigzag.refl (A := pairPresheaves A B) (cube,b)
  | _, _, .forward line => .forward (pairPath line (fixedPath B b))
  | _, _, .backward line => .backward (pairPath line (fixedPath B b))
  | _, _, .thenPath one next => .thenPath (firstZigzag b one) (firstZigzag b next)

private def secondZigzag (a : A.At d) : ∀ {b b' : B.At d}, Zigzag b b' → Zigzag (A := pairPresheaves A B) (a,b) (a,b')
  | _, _, .refl cube => Zigzag.refl (A := pairPresheaves A B) (a,cube)
  | _, _, .forward line => .forward (pairPath (fixedPath A a) line)
  | _, _, .backward line => .backward (pairPath (fixedPath A a) line)
  | _, _, .thenPath one next => .thenPath (secondZigzag a one) (secondZigzag a next)

def pairComponents : Components A d → Components B d → Components (pairPresheaves A B) d :=
  Quotient.lift₂ (fun a b => component (A := pairPresheaves A B) (a,b))
    (fun _ b a' _ first second => by
      obtain ⟨first⟩ := first
      obtain ⟨second⟩ := second
      exact component_eq_iff.mpr ⟨.thenPath (firstZigzag b first) (secondZigzag a' second)⟩)

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.GuardedSaturatedEquivalences.GeneralizedCubes

namespace NatCubical.Glue.Sections.SignatureNativeFieldCubes

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawSignature)
open SignatureKaposiKovacsBinding (Fields)
open SignatureKaposiKovacsDisplayedTelescope (basePrefix)
open SignatureMixedDependentChoices (OverMap)
open SignatureNativeFieldAnchors (Environment)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownMappingPaths (paths endpoint)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.GuardedSaturatedEquivalences.GeneralizedCubes
  (Components component componentMap component_eq_iff pairComponents)

universe u

noncomputable section

section Composition

variable {X Y Z W : Context.{u}} {sourceHost middleHost lastHost targetHost : Host.{u}}
  {first middle last final : Scope.{u}} {written : RawSignature}
  {leftFields : Fields sourceHost first written} {middleFields : Fields middleHost middle written}
  {lastFields : Fields lastHost last written} {finalFields : Fields targetHost final written}
  {p : Map X first.total} {q : Map Y middle.total} {r : Map Z last.total} {s : Map W final.total}
  (left : OverMap (basePrefix leftFields) p) (shared : OverMap (basePrefix middleFields) q)
  (lastModel : OverMap (basePrefix lastFields) r) (finalModel : OverMap (basePrefix finalFields) s)
  (f : Map X Y) (g : Map Y Z) (h : Map Z W) {d : Nat}

def composeComponents (first : Components (traces left shared f) d) (next : Components (traces shared lastModel g) d) :
    Components (traces left lastModel (f.thenMap g)) d :=
  componentMap (composeTraces left shared lastModel f g) (pairComponents first next)

/-- The actual recursive associator gives strict associativity after passing to cubical components,
at rank zero and with arbitrary fixed exterior dimension. -/
theorem composeComponents_assoc
    (first : Components (traces left shared f) d) (next : Components (traces shared lastModel g) d)
    (last : Components (traces lastModel finalModel h) d) :
    composeComponents left lastModel finalModel (f.thenMap g) h (composeComponents left shared lastModel f g first next) last =
      composeComponents left shared finalModel f (g.thenMap h) first (composeComponents shared lastModel finalModel g h next last) := by
  refine Quotient.inductionOn₃ first next last fun a b c => ?_
  let triple : (composableTriples left shared lastModel finalModel f g h).At d := ((a,b),c)
  exact component_eq_iff.mpr ⟨.forward ⟨(traceAssociator left shared lastModel finalModel f g h).apply triple,
    traceAssociator_left left shared lastModel finalModel f g h triple,
    traceAssociator_right left shared lastModel finalModel f g h triple⟩⟩

end Composition

section Units

variable {X Y : Context.{u}} {sourceHost targetHost : Host.{u}} {first last : Scope.{u}} {written : RawSignature}
  {leftFields : Fields sourceHost first written} {rightFields : Fields targetHost last written}
  {p : Map X first.total} {q : Map Y last.total}
  (left : OverMap (basePrefix leftFields) p) (right : OverMap (basePrefix rightFields) q) (move : Map X Y)

private theorem env_weaken_lift {rank degree : Nat} (environment : Environment p q move rank) (sub : CubeSub rank degree) :
    (environment.restrict (CubeSub.weaken : CubeSub rank (rank+1))).restrict sub.lift =
      (environment.restrict sub).restrict CubeSub.weaken :=
  (environment.restrict_compose CubeSub.weaken sub.lift).trans
    ((congrArg environment.restrict (weaken_lift sub)).trans
      (environment.restrict_compose sub CubeSub.weaken).symm)

/-- Package the two recursively constructed unit cubes as maps of the comparison presheaf. -/
def traceLeftUnit : Map (traces left right move) (paths (traces left right move)) where
  apply cube := ⟨cube.1.restrict CubeSub.weaken, cube.2.leftUnit⟩
  natural cube sub := Sigma.ext (env_weaken_lift move cube.1 sub) (cube.2.leftUnit_restrict sub)

def traceRightUnit : Map (traces left right move) (paths (traces left right move)) where
  apply cube := ⟨cube.1.restrict CubeSub.weaken, cube.2.rightUnit⟩
  natural cube sub := Sigma.ext (env_weaken_lift move cube.1 sub) (cube.2.rightUnit_restrict sub)

variable {rank : Nat} (cube : (traces left right move).At rank)

private theorem env_face (side : Bool) :
    (cube.1.restrict (CubeSub.weaken : CubeSub rank (rank+1))).restrict (CubeSub.close side) = cube.1 :=
  (cube.1.restrict_compose CubeSub.weaken (CubeSub.close side)).trans cube.1.restrict_id

theorem traceLeftUnit_zero :
    (endpoint _ false).apply ((traceLeftUnit left right move).apply cube) =
      (composeTraces left left right (Map.identityMap X) move).apply (⟨cube.1.sourceIdentity, cube.2.sourceIdentity⟩, cube) :=
  Sigma.ext ((env_face left right move cube false).trans (cube.1.sourceIdentity_thenMap sourceHost).symm) cube.2.leftUnit_zero

theorem traceLeftUnit_one : (endpoint _ true).apply ((traceLeftUnit left right move).apply cube) = cube :=
  Sigma.ext (env_face left right move cube true) cube.2.leftUnit_one

theorem traceRightUnit_zero :
    (endpoint _ false).apply ((traceRightUnit left right move).apply cube) =
      (composeTraces left right right move (Map.identityMap Y)).apply (cube, ⟨cube.1.targetIdentity, cube.2.targetIdentity⟩) :=
  Sigma.ext ((env_face left right move cube false).trans (cube.1.thenMap_targetIdentity targetHost).symm) cube.2.rightUnit_zero

theorem traceRightUnit_one : (endpoint _ true).apply ((traceRightUnit left right move).apply cube) = cube :=
  Sigma.ext (env_face left right move cube true) cube.2.rightUnit_one

theorem composeComponents_leftUnit :
    composeComponents left left right (Map.identityMap X) move
      (component ⟨cube.1.sourceIdentity, cube.2.sourceIdentity⟩) (component cube) = component cube :=
  component_eq_iff.mpr ⟨.forward ⟨(traceLeftUnit left right move).apply cube,
    traceLeftUnit_zero left right move cube, traceLeftUnit_one left right move cube⟩⟩

theorem composeComponents_rightUnit :
    composeComponents left right right move (Map.identityMap Y)
      (component cube) (component ⟨cube.1.targetIdentity, cube.2.targetIdentity⟩) = component cube :=
  component_eq_iff.mpr ⟨.forward ⟨(traceRightUnit left right move).apply cube,
    traceRightUnit_zero left right move cube, traceRightUnit_one left right move cube⟩⟩

end Units

end
end NatCubical.Glue.Sections.SignatureNativeFieldCubes
