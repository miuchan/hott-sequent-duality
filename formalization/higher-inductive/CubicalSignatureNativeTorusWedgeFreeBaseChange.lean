import CubicalSignatureNativeCheckedTorusWedgeBaseChange

namespace NatCubical.Glue.Sections.SignatureNativeTorusWedgeFreeBaseChange

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativeRelativeKanSmallness (Small)
open SignatureNativeRawTorusProduct (Wedge wedge)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeSmallAttachmentModels (Model Arrow)
open SignatureNativeTorusWedgeEquivalences (under equivalence globularWedge originalFree globularFree
  originalInitial globularInitial compareFree)
open SignatureNativeTorusWedgeBaseChange (change comparison)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.GuardedCarrierReflection

universe u

noncomputable section

variable {K : Context.{u}} {P : Prefix K} (arity : Shape P.paths)
  (base : ∀ X : P.models.Obj, Small.{u} (arity.space X))
  {first next : Model (attachment arity Wedge.{u})} (f : Arrow first next)

/-- The initial raw attachment receives the entire new route through
    the arrow of chosen wedges. -/
def originalTransition : (under arity first wedge).Hom (originalFree arity base first)
    ((change arity wedge f).obj (originalFree arity base next)) :=
  (originalInitial arity base first).arrow _

def globularTransition : (under arity first globularWedge).Hom (globularFree arity base first)
    ((change arity globularWedge f).obj (globularFree arity base next)) :=
  (globularInitial arity base first).arrow _

/-- The canonical isomorphism of the two free attachments commutes
    with their transitions, using the base change comparison. -/
theorem compareFree_natural :
    (under arity first globularWedge).thenDo
        ((under arity first globularWedge).thenDo
          ((equivalence arity base first).forward.map (originalTransition arity base f))
          ((comparison arity base f).inverse (originalFree arity base next)).inv)
        ((change arity globularWedge f).map (compareFree arity base next)) =
      (under arity first globularWedge).thenDo (compareFree arity base first) (globularTransition arity base f) :=
  let initial := (equivalence arity base first).initialForward (originalInitial arity base first)
  (initial.unique _ _).trans (initial.unique _ _).symm

section Actual

open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativePrefixLexicalSites (Site)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeCheckedTorusPrefix (installed)
open SignatureNativeCheckedTorusWedgeBaseChange (chosenArrow)

variable {scope : Scope.{u}} (site : Site P.paths scope) (host : Host.{u}) (converts : Reflexive host)
  {X Y : (installed site host converts).models.Obj} (move : (installed site host converts).models.Hom X Y)
  (smallBase : ∀ Z : P.models.Obj, Small.{u} (site.input.space Z))

abbrev checked_compareFree_natural := compareFree_natural site.input smallBase (chosenArrow site host converts move)

end Actual
end
end NatCubical.Glue.Sections.SignatureNativeTorusWedgeFreeBaseChange
