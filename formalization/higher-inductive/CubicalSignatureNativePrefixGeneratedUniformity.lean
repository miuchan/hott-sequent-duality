import CubicalSignatureNativePrefixCompatibleUniformity
import CubicalSignatureNativePrefixGuardUniformity
import CubicalSignatureNativePrefixTableUniformity
import CubicalSignatureNativeOrdinaryPathUniformity

namespace NatCubical.Glue.Sections.SignatureNativePrefixGeneratedUniformity

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixExactExpressions (Generated)
open SignatureNativePrefixRelativeInputUniformity (matchingMap)
open SignatureNativePrefixCompatibleUniformity (compatibleUniform compatibleUniformLeft productUniform)
open SignatureNativePrefixGuardUniformity (shapeUniform)
open SignatureNativePrefixTableUniformity (tableUniform)
open SignatureNativeOrdinaryPathUniformity (pathUniform)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)
open BrownDenominators (UniformFillers)

universe u x y

noncomputable section

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  {X Y : C.Obj} (f : C.Hom X Y)

private abbrev Uniform (S : Shape P) := UniformFillers (over := S.change f) Cofibrations.original

/-- These are exactly the index and total-index matching tests of the
    actual native carrier arrow. -/
structure Native where
  index : UniformFillers (over := (carrier.map f).index.value) Cofibrations.original
  relative : UniformFillers (over := SignatureNativeDependentSorts.matchingMap (carrier.map f)) Cofibrations.original

/-- For compatible pullbacks choose one leg's relative matching operation
    and recurse on the other leg. The other grammar nodes use their already
    chosen recursive operations, including arbitrary fixed external tables. -/
def Requirements : {S : Shape P} → Generated P S → Type (u+1)
  | _, .index => PUnit
  | _, .total => PUnit
  | _, .fixed _ => PUnit
  | _, .paths body => Requirements body
  | _, .products _ entries => ∀ j, Requirements (entries j)
  | _, .compatible l r left right _ =>
      (Requirements left × UniformFillers (over := matchingMap r f) Cofibrations.original) ⊕
      (UniformFillers (over := matchingMap l f) Cofibrations.original × Requirements right)
  | _, .table _ _ body => Requirements body
  | _, .guard _ _ body => Requirements body

/-- Produce the actual uniform arity change from the existing checked
    `Generated` syntax and the reached relative matching tests. -/
def follows (base : Native (carrier := carrier) f) : {S : Shape P} → (proof : Generated P S) → Requirements f proof → Uniform f S
  | _, .index, _ => base.index
  | _, .total, _ => base.relative.compose (base.index.pullback (carrier.obj Y).projection.value)
  | _, .fixed K, _ => UniformFillers.identity K Cofibrations.original
  | _, .paths (S := S) body, testimony => pathUniform (S.change f) (follows base body testimony)
  | _, .products parts entries, testimony => productUniform parts f (fun j => follows base (entries j) (testimony j))
  | _, .compatible l r left right _, testimony =>
      match testimony with
      | .inl ⟨earlier, matching⟩ => compatibleUniform l r f (follows base left earlier) matching
      | .inr ⟨matching, earlier⟩ => compatibleUniformLeft l r f matching (follows base right earlier)
  | _, .table q coordinate body, testimony =>
      tableUniform q _ (coordinate.natural f).symm (follows base body testimony)
  | _, .guard parameter face body, testimony => shapeUniform _ parameter face f (follows base body testimony)

/-- Native marking provides the exact base operations for the recursion. -/
def Native.ofMarked (marked : SignatureNativeDependentSorts.Marked (carrier.map f)) : Native (carrier := carrier) f :=
  ⟨Classical.choice marked.1, Classical.choice marked.2⟩


/-- Apply the checked grammar directly to a marked earlier prefix map. -/
def markedArity {S : Shape P} (proof : Generated P S) (localTests : Requirements f proof)
    (marked : SignatureNativeDependentSorts.Marked (carrier.map f)) : Uniform f S :=
  follows f (Native.ofMarked f marked) proof localTests

end
end NatCubical.Glue.Sections.SignatureNativePrefixGeneratedUniformity
