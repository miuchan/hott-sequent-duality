import CubicalSignatureNativePrefixCodeLineModels
import CubicalSignatureNativeGuardedTerminal
import CubicalSignatureNativeCodeLineInitiality
import CubicalSignatureLexicalReflexivityRecheck

namespace NatCubical.Glue.Sections.SignatureNativePrefixCodeLineTerminalObstruction

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context CodeIdentity)
open SignatureSurface (Term)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape external)
open SignatureNativePrefixCodeLineModels (Endpoint Model Arrow category codeIdentityAt)
open SignatureNativeCodeLineGeometry (Realized)
open SignatureNativeCodeLineInitiality (emptyFamily emptyArrow)
open SignatureNativePointedRoofs (unitFamily unit)
open SignatureNativeGuardedCellModelsPullbacks (nativeCarrier)
open SignatureNativeDependentSortDisplays (identitySort)
open SignatureNativeGuardedTerminal (terminalSort toTerminal toTerminal_unique)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Functor)

universe u x y

noncomputable section

section Necessary

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  {S : Shape P} {ends : Bool → Endpoint S}

private def retagEquivalence {A : Context.{u}} {first last shiftedFirst shiftedLast : Fibrant.{u+1,u} A}
    (lower : first = shiftedFirst) (upper : last = shiftedLast) (old : RelativeEquivalence first last) :
    RelativeEquivalence shiftedFirst shiftedLast := by
  cases lower
  cases upper
  exact old

/-- A strict code-line model supplies an actual relative equivalence of both chosen displays. -/
def endpointEquivalence (value : Model ends) :
    RelativeEquivalence ((ends false).family value.old) ((ends true).family value.old) :=
  retagEquivalence (Russell.decodeFibrant_classify _) (Russell.decodeFibrant_classify _) value.realizes.equivalence

theorem inhabited_upper (value : Model ends) {d : Nat}
    (point : ((ends false).family value.old).family.total.At d) :
    Nonempty (((ends true).family value.old).family.total.At d) :=
  ⟨(endpointEquivalence value).forward.value.apply point⟩

end Necessary

section NativeCounterexample

/-- A disconnected external base, with every cube at exactly one of the two labels. -/
def base : Context.{0} where
  At _ := ULift.{1} Bool
  restrict point _ := point
  identity _ := rfl
  compose _ _ _ := rfl
  congruent _ _ _ _ := rfl

private def supported (side : Bool) : Displayed.{1,0} base where
  fibre point := { value : PUnit.{1} // point.down = side }
  restrict point _ := point
  identity _ := HEq.rfl
  compose _ _ _ := HEq.rfl
  congruent := by intros; rfl

private theorem displayed_ext {A : Context.{u}} (F : Displayed.{u+1,u} A) (thin : ∀ {d} (point : A.At d), Subsingleton (F.fibre point))
    {d : Nat} {one two : F.total.At d} (baseEq : one.1 = two.1) : one = two := by
  rcases one with ⟨first, value⟩
  rcases two with ⟨last, another⟩
  change first = last at baseEq
  subst last
  exact Sigma.ext rfl (heq_of_eq ((thin first).elim value another))

private def supportedFamily (side : Bool) : Fibrant.{1,0} base where
  family := supported side
  kan := {
    compose box _ := box.cap
    atUpper box _ := box.capAt
    natural _ _ _ := rfl
    full box _ active := by
      apply displayed_ext (supported side) (fun point => by
        change Subsingleton { val : PUnit.{1} // point.down = side }
        exact ⟨fun one two => Subtype.ext (Subsingleton.elim one.val two.val)⟩)
      have reads := box.sideAt CubeSub.identity active
      exact box.capAt.trans reads.symm }

def vertexModel (side : Bool) : SignatureNativeDependentSorts.Model base := identitySort (supportedFamily side)

abbrev A := external (SignatureNativePrefixPaths.native base) base

def Supports (old : SignatureNativeDependentSorts.Model base) (side : Bool) : Prop :=
  ∃ point : old.index.family.total.At 0, point.1.down = side

def both (old : SignatureNativeDependentSorts.Model base) : Prop := Supports old false ∧ Supports old true

theorem supports_along {X Y : SignatureNativeDependentSorts.Model base} (move : SignatureNativeDependentSorts.Arrow X Y)
    {side : Bool} (inhabited : Supports X side) : Supports Y side := by
  obtain ⟨point, uses⟩ := inhabited
  exact ⟨move.index.value.apply point, (congrArg ULift.down (move.index.over point)).trans uses⟩

theorem vertex_support (side : Bool) : Supports (vertexModel side) side := ⟨⟨⟨side⟩, ⟨(), rfl⟩⟩, rfl⟩

theorem vertex_single {side corner : Bool} (selected : Supports (vertexModel side) corner) : corner = side := by
  obtain ⟨point, there⟩ := selected
  exact there.symm.trans point.2.property

theorem vertex_not_both (side : Bool) : ¬ both (vertexModel side) := by
  intro conflict
  have impossible := (vertex_single conflict.1).trans (vertex_single conflict.2).symm
  cases impossible

private def lowerFamily (old : SignatureNativeDependentSorts.Model base) : Fibrant.{1,0} base := by
  classical
  exact if both old then unitFamily base else emptyFamily base

private theorem lower_present {old : SignatureNativeDependentSorts.Model base} (admitted : both old) : lowerFamily old = unitFamily base := by
  unfold lowerFamily
  rw [ite_eq_left admitted]

private theorem lower_absent {old : SignatureNativeDependentSorts.Model base} (inadmissible : ¬ both old) : lowerFamily old = emptyFamily base := by
  unfold lowerFamily
  rw [ite_eq_right inadmissible]

private theorem lower_thin (old : SignatureNativeDependentSorts.Model base) {d : Nat} (point : base.At d) :
    Subsingleton ((lowerFamily old).family.fibre point) := by
  classical
  by_cases admitted : both old
  · rw [lower_present admitted]
    change Subsingleton PUnit.{1}
    infer_instance
  · rw [lower_absent admitted]
    change Subsingleton PEmpty.{1}
    infer_instance

private def lowerMap {X Y : SignatureNativeDependentSorts.Model base} (move : SignatureNativeDependentSorts.Arrow X Y) :
    FamilyMap (lowerFamily X).family.projection (lowerFamily Y).family.projection (Map.identityMap base) := by
  classical
  by_cases admitted : both X
  · have kept : both Y := ⟨supports_along move admitted.1, supports_along move admitted.2⟩
    rw [lower_present admitted, lower_present kept]
    exact FamilyMap.identityFamily _
  · rw [lower_absent admitted]
    exact emptyArrow _

private def lowerEndpoint : Endpoint A where
  family := lowerFamily
  change := lowerMap
  map_id X := Map.equal_of_apply_eq fun point =>
    displayed_ext (lowerFamily X).family (lower_thin X) ((lowerMap (SignatureNativeDependentSorts.Arrow.id X)).over point)
  map_comp {_X _Y Z} f g := Map.equal_of_apply_eq fun point =>
    displayed_ext (lowerFamily Z).family (lower_thin Z) (((lowerMap (f.thenMap g)).over point).trans
      (((lowerMap g).over ((lowerMap f).value.apply point)).trans ((lowerMap f).over point)).symm)

private def upperEndpoint : Endpoint A where
  family _ := emptyFamily base
  change _ := emptyArrow _
  map_id _ := Map.equal_of_apply_eq fun point => point.2.elim
  map_comp _ _ := Map.equal_of_apply_eq fun point => point.2.elim

def endpoints : Bool → Endpoint A
  | false => lowerEndpoint
  | true => upperEndpoint

private abbrev emptyCode := (emptyFamily base).classify

/-- Each single-vertex old model admits the actual reflexive empty code line. -/
def vertexLine (side : Bool) : Model endpoints := by
  have same : CodeIdentity.reflexive emptyCode = codeIdentityAt endpoints (vertexModel side) :=
    congrArg (fun family : Fibrant.{1,0} base => CodeIdentity.mk family.classify emptyCode) (lower_absent (vertex_not_both side)).symm
  exact Model.ofRealized endpoints (vertexModel side) (Realized.fromProof
    (same ▸ SignatureLexicalReflexivityRecheck.codeReflexivity (Term.named emptyCode)))

theorem no_model_over_both (value : Model endpoints) : ¬ both value.old := by
  intro admitted
  have lower : ((endpoints false).family value.old) = unitFamily base := lower_present admitted
  let selected : ((endpoints false).family value.old).family.total.At 0 :=
    lower.symm ▸ (unit base).point.apply (d := 0) ⟨false⟩
  obtain ⟨impossible⟩ := inhabited_upper value selected
  exact impossible.2.elim

/-- The old native category has its usual strict terminal model. -/
theorem old_has_terminal : ∃ target : SignatureNativeDependentSorts.Model base,
    ∀ source, ∃ (move : SignatureNativeDependentSorts.Arrow source target), ∀ other, other = move :=
  ⟨terminalSort base, fun source => ⟨toTerminal source, toTerminal_unique source⟩⟩

theorem old_terminal_no_extension (value : Model endpoints) : value.old ≠ terminalSort base := by
  intro terminal
  have bothCorners : both (terminalSort base) :=
    ⟨supports_along (toTerminal (vertexModel false)) (vertex_support false),
      supports_along (toTerminal (vertexModel true)) (vertex_support true)⟩
  exact no_model_over_both value (terminal.symm ▸ bothCorners)

/-- There is no common strict receiving object for the two realized code-line models.
    In particular the strict code-line category over this native prefix has no terminal object. -/
theorem no_weak_terminal : ¬ ∃ target : Model endpoints, ∀ source : Model endpoints, Nonempty (Arrow source target) := by
  rintro ⟨target, accepts⟩
  obtain ⟨first⟩ := accepts (vertexLine false)
  obtain ⟨last⟩ := accepts (vertexLine true)
  exact (no_model_over_both target) ⟨supports_along first.native.old (vertex_support false),
    supports_along last.native.old (vertex_support true)⟩

end NativeCounterexample

end
end NatCubical.Glue.Sections.SignatureNativePrefixCodeLineTerminalObstruction
