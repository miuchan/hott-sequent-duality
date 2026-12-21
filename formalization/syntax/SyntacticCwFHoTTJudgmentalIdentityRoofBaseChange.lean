import SyntacticCwFHoTTJudgmentalLiteralPathBaseChange
import SyntacticCwFHoTTJudgmentalResolvedFibreDirectComparison

namespace SyntacticCwF.HoTTComprehension.Judgmental.Identities

open NatCubical.Glue.Sections
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Inverse Functor)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.OperationalHypercovers (Cocycle)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.GuardedCarrierReflection (composeInverse)
open SignatureSimplicialRealization (Simplicial)
open SignatureCocycleNerveInitiality (mapEndpoints)

noncomputable section

variable {Γ Δ : TelescopeContext} (A : Family Γ) (a b : Member A) (u : Arrow Δ Γ)

private abbrev moved := pullFamily A u
private abbrev first := pullMember u a
private abbrev next := pullMember u b

private theorem identityTypeCheck :
    HoTTJudgments.TypeEquality Δ.written (pullType (written A a b) (representative u)).val
      (written (moved A u) (first A a u) (next A b u)).val := by
  apply familyClass_eq_iff.mp
  have declared : familyClass (pullType (written A a b) (representative u)) = pullFamily (form A a b) u := by
    change pullFamily (form A a b) (classOf (representative u)) = _
    rw [classOf_representative]
  exact declared.trans (pull_form A a b u)

private def convertDisplay {S : TelescopeContext} {T V : TypeAt S}
    (same : HoTTJudgments.TypeEquality S.written T.val V.val) :
    FibrantSlice.Arrow (writtenDisplay T) (writtenDisplay V) :=
  ⟨classOf (convertExtension same), congrArg classOf (convertExtension_projection same)⟩

private def convertDisplayInverse {S : TelescopeContext} {T V : TypeAt S}
    (same : HoTTJudgments.TypeEquality S.written T.val V.val) :
    Inverse (E := FibrantSlice.category S) (convertDisplay same) :=
  ⟨convertDisplay same.symm,
    FibrantSlice.Arrow.ext (congrArg classOf (convertExtension_inverse same).forward_inv),
    FibrantSlice.Arrow.ext (congrArg classOf (convertExtension_inverse same).inv_forward)⟩

private def renameArrow {S : TelescopeContext} {X Y X' Y' : FibrantSlice.Object S}
    (first : X = X') (next : Y = Y') (arrow : FibrantSlice.Arrow X Y) : FibrantSlice.Arrow X' Y' :=
  first ▸ next ▸ arrow

private def renameInverse {S : TelescopeContext} {X Y X' Y' : FibrantSlice.Object S}
    (first : X = X') (next : Y = Y') {arrow : FibrantSlice.Arrow X Y}
    (inverse : Inverse (E := FibrantSlice.category S) arrow) :
    Inverse (E := FibrantSlice.category S) (renameArrow first next arrow) := by
  cases first
  cases next
  exact inverse

private theorem namedBase :
    FibrantSlice.BaseChange.object (classOf (representative u)) (writtenDisplay (written A a b)) =
      FibrantSlice.BaseChange.object u (writtenDisplay (written A a b)) :=
  congrArg (fun f => FibrantSlice.BaseChange.object f (writtenDisplay (written A a b))) (classOf_representative u)

private def compareReindexedIdentity :
    FibrantSlice.Arrow
      (FibrantSlice.BaseChange.object u (writtenDisplay (written A a b)))
      (writtenDisplay (written (moved A u) (first A a u) (next A b u))) :=
  renameArrow (namedBase A a b u) rfl
    ((reindexWritten (written A a b) (representative u)).thenMap (convertDisplay (identityTypeCheck A a b u)))

private def movedComparisonInverse :
    Inverse (E := FibrantSlice.category Δ) (compareReindexedIdentity A a b u) :=
  renameInverse (namedBase A a b u) rfl
    (composeInverse (reindexWrittenInverse (written A a b) (representative u))
      (convertDisplayInverse (identityTypeCheck A a b u)))

/-- The chosen pullback of the original fixed-endpoint identity
    display agrees over the new base with the original written
    identity of the two substituted members. -/
def reindexIdentityDisplay :
    FibrantSlice.Arrow (FibrantSlice.BaseChange.object u (fixedEndpointObject A a b))
      (fixedEndpointObject (moved A u) (first A a u) (next A b u)) :=
  renameArrow (congrArg (FibrantSlice.BaseChange.object u) (fixedEndpointObject_identity A a b).symm)
    (fixedEndpointObject_identity (moved A u) (first A a u) (next A b u)).symm (compareReindexedIdentity A a b u)

def reindexIdentityDisplayInverse :
    Inverse (E := FibrantSlice.category Δ) (reindexIdentityDisplay A a b u) :=
  renameInverse (congrArg (FibrantSlice.BaseChange.object u) (fixedEndpointObject_identity A a b).symm)
    (fixedEndpointObject_identity (moved A u) (first A a u) (next A b u)).symm (movedComparisonInverse A a b u)

private abbrev original := HammockRoofWords.sliceAcyclicRoofs (FibrantSlice.terminal Γ) (fixedEndpointObject A a b)
private abbrev target := HammockRoofWords.sliceAcyclicRoofs (FibrantSlice.terminal Δ)
  (fixedEndpointObject (moved A u) (first A a u) (next A b u))
private abbrev prior := FibrantSlice.BaseChange.functor u
private abbrev base := FibrantSlice.toTerminal (FibrantSlice.BaseChange.object u (FibrantSlice.terminal Γ))
private abbrev gauge := reindexIdentityDisplay A a b u
private theorem baseMark : FibrantSlice.Marked (base u) :=
  (FibrantSlice.hypercovers Δ).isomorphisms ⟨FibrantSlice.terminalComparisonInverse u⟩

/-- Pull every original acyclic identity-section roof along the given
    base arrow and retain its full refinement diagram in the actual
    reindexed identity display. -/
def reindexIdentityRoofs : Functor (original A a b) (target A a b u) :=
  mapEndpoints FibrantSlice.Marked FibrantSlice.Marked (FibrantSlice.hypercovers Δ) (prior u)
    (fun arrow mark => FibrantSlice.BaseChange.preservesMarked u arrow mark)
    (base u) (gauge A a b u) (baseMark u)

def reindexIdentityRoofNerve : Simplicial.Map (Simplicial.nerve (original A a b))
    (Simplicial.nerve (target A a b u)) :=
  Simplicial.nerveMap (reindexIdentityRoofs A a b u)

/-- The selected acyclic denominator is the original reindexed
    denominator followed by the actual terminal comparison. -/
theorem reindexIdentityRoofs_left (r : (original A a b).Obj) :
    ((reindexIdentityRoofs A a b u).obj r).left = ((prior u).map r.left).thenMap (base u) := rfl

/-- The original whole identity section is pulled and then read
    through the written identity-display comparison. -/
theorem reindexIdentityRoofs_right (r : (original A a b).Obj) :
    ((reindexIdentityRoofs A a b u).obj r).right = ((prior u).map r.right).thenMap (gauge A a b u) := rfl

/-- Each refinement of acyclic identity roofs keeps the original
    reindexed apex map. -/
theorem reindexIdentityRoofs_refinement {r s : (original A a b).Obj} (f : (original A a b).Hom r s) :
    ((reindexIdentityRoofs A a b u).map f).value = (prior u).map f.value := rfl

end
end SyntacticCwF.HoTTComprehension.Judgmental.Identities
