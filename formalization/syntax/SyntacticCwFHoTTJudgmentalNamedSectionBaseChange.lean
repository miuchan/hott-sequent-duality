import SyntacticCwFHoTTJudgmentalLiteralSectionPaths
import SyntacticCwFHoTTJudgmentalSectionBaseChange

namespace SyntacticCwF.HoTTComprehension.Judgmental.Identities

open FibrantSlice (Object terminal terminalComparisonInverse)
open FibrantSlice.BaseChange (selected map)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Inverse)
open HoTTJudgments (TermEquality TypeEquality)

noncomputable section

variable {Γ Δ : TelescopeContext} (A : Family Γ) (u : Arrow Δ Γ)

local infixr:70 " ≫ " => Judgmental.comp
local infixr:70 " ≫ₛ " => FibrantSlice.Arrow.thenMap

private abbrev old := familyRepresentative A
private abbrev new := familyRepresentative (pullFamily A u)
private abbrev writtenPull := pullType (old A) (representative u)
private abbrev changeObject := FibrantSlice.BaseChange.object u (writtenDisplay (old A))

private def conversion : FibrantSlice.Arrow (writtenDisplay (writtenPull A u)) (writtenDisplay (new A u)) :=
  ⟨classOf (convertExtension (Products.pulledDeclaration A u).symm),
    congrArg classOf (convertExtension_projection (Products.pulledDeclaration A u).symm)⟩

private def changeArrow {S B : TelescopeContext} {first next : Arrow S B}
    (same : first = next) {X : Object B} {Y : Object S}
    (f : FibrantSlice.Arrow (FibrantSlice.BaseChange.object first X) Y) :
    FibrantSlice.Arrow (FibrantSlice.BaseChange.object next X) Y :=
  same ▸ f

private theorem changeArrow_reads {S B : TelescopeContext} {first next : Arrow S B}
    (same : first = next) {X : Object B} {Y : Object S}
    (f : FibrantSlice.Arrow (FibrantSlice.BaseChange.object first X) Y) (p : Arrow Y.total X.total)
    (reads : f.value ≫ p = (selected first X).square.right) :
    (changeArrow same f).value ≫ p = (selected next X).square.right := by
  cases same
  exact reads

/-- The selected slice pullback of the old written declaration, in the
    original chosen representative of the substituted family. -/
def reindexNamedDisplay : FibrantSlice.Arrow (changeObject A u) (writtenDisplay (new A u)) :=
  changeArrow (classOf_representative u) ((reindexWritten (old A) (representative u)) ≫ₛ conversion A u)

private theorem reindexNamedDisplay_right_written :
    (reindexNamedDisplay A u).value ≫ classOf (Products.reindexing A u) =
      (selected u (writtenDisplay (old A))).square.right := by
  let e := Products.pulledDeclaration A u
  let raw := representative u
  let oldSide := reindexWritten (old A) raw
  let f := (conversion A u).value
  let b := classOf (convertExtension e)
  let p := classOf (liftDisplay (old A) raw)
  have cancel : f ≫ b = category.id _ := congrArg classOf (convertExtension_inverse e).inv_forward
  have reads : (oldSide.value ≫ f) ≫ (b ≫ p) = (selected (classOf raw) (writtenDisplay (old A))).square.right :=
    (category.assoc oldSide.value f (b ≫ p)).trans
      ((congrArg (comp oldSide.value) (category.assoc f b p).symm).trans
        ((congrArg (fun h => oldSide.value ≫ h ≫ p) cancel).trans
          ((congrArg (comp oldSide.value) (category.id_then p)).trans (reindexWritten_right (old A) raw))))
  exact changeArrow_reads (classOf_representative u) (oldSide ≫ₛ conversion A u) _ reads

/-- Its whole original substitution is the split-comprehension lift of
    the given base arrow, including the newest dependent coordinate. -/
theorem reindexNamedDisplay_right :
    (reindexNamedDisplay A u).value ≫ comprehension.lift A u =
      (selected u (writtenDisplay (old A))).square.right :=
  (congrArg (comp (reindexNamedDisplay A u).value) (Products.reindexing_class A u).symm).trans
    (reindexNamedDisplay_right_written A u)

private theorem writtenMember_read (a : Member A) :
    (readMember A (writtenMember A a).value).val = a.val := by
  let orig := endpoint A a
  let T := old A
  let value := memberAt T a.val (a.property.trans (familyClass_representative A).symm)
  have straight := readMember_literal A orig.val rfl
  have typeRead : pullType T (thenDo orig.val (project T)) = T :=
    (congrArg (pullType T) orig.property).trans (pullType_identity T)
  have read : (member T orig.val).val = value.val := by
    change (orig.val.val 0) = value.val
    change ((pullType_identity T).symm ▸ value : TermAt (pullType T (identity Γ))).val = value.val
    exact cast_value (pullType_identity T).symm value
  change (readMember A (classOf orig.val)).val = a.val
  exact straight.trans ((congrArg judgmentClass (writtenJudgment_ext typeRead read)).trans
    (memberAt_reads T a.val (a.property.trans (familyClass_representative A).symm)))
where
  cast_value {Γ : TelescopeContext} {P Q : TypeAt Γ} (same : P = Q) (x : TermAt P) :
      (same ▸ x : TermAt Q).val = x.val := by
    cases same
    rfl

private theorem terminalBack_right :
    (terminalComparisonInverse u).inv.value ≫ (selected u (terminal Γ)).square.right = u := by
  let back := (terminalComparisonInverse u).inv
  let pb := (selected u (terminal Γ)).square
  exact (congrArg (comp back.value) (category.then_id pb.right).symm).trans
    ((congrArg (comp back.value) pb.square.symm).trans
      ((category.assoc back.value pb.left u).symm.trans
        ((congrArg (· ≫ u) back.over).trans (category.id_then u))))

private theorem memberValues {F G : Family Δ} {a : Member F} {b : Member G}
    (types : F = G) (same : HEq a b) : a.val = b.val := by
  cases types
  exact congrArg Subtype.val (eq_of_heq same)

/-- Pull back a written named section along any judgmental base
    substitution, using the selected fibrant-slice pullback and both
    original comparisons. -/
def pullNamedSection (a : Member A) : FibrantSlice.Arrow (terminal Δ) (writtenDisplay (new A u)) :=
  (terminalComparisonInverse u).inv ≫ₛ map u (writtenMember A a) ≫ₛ reindexNamedDisplay A u

private theorem pullNamedSection_right (a : Member A) :
    (pullNamedSection A u a).value ≫ comprehension.lift A u = u ≫ (writtenMember A a).value := by
  let back := (terminalComparisonInverse u).inv.value
  let mid := (map u (writtenMember A a)).value
  let last := (reindexNamedDisplay A u).value
  let l := comprehension.lift A u
  let p := (selected u (writtenDisplay (old A))).square.right
  let q := (selected u (terminal Γ)).square.right
  let a₀ := (writtenMember A a).value
  change (back ≫ mid ≫ last) ≫ l = _
  exact (category.assoc back (mid ≫ last) l).trans
    ((congrArg (comp back) (category.assoc mid last l)).trans
      ((congrArg (fun h => back ≫ mid ≫ h) (reindexNamedDisplay_right A u)).trans
        ((congrArg (comp back) (FibrantSlice.BaseChange.map_right u (writtenMember A a))).trans
          ((category.assoc back q a₀).symm.trans (congrArg (· ≫ a₀) (terminalBack_right u))))))

/-- The actual reindexed section is exactly the original written
    name of the substituted member, including when the chosen written
    representative of its family changes. -/
theorem pullNamedSection_exact (a : Member A) :
    pullNamedSection A u a = writtenMember (pullFamily A u) (pullMember u a) := by
  let base := pullFamily A u
  let moved := pullNamedSection A u a
  let result := writtenMember base (pullMember u a)
  let prior := writtenMember A a
  apply FibrantSlice.Arrow.ext
  apply comprehension.extension_ext base
  · exact moved.over.trans result.over.symm
  · have reads : HEq (readMember base moved.value) (readMember A (u ≫ prior.value)) :=
      (comprehension.lift_member A u moved.value).symm.trans
        (comprehension.member_congr A (pullNamedSection_right A u a))
    have transported := reads.trans (readMember_pull A prior.value u)
    have family : pullFamily base (moved.value ≫ projection base) = pullFamily (pullFamily A (prior.value ≫ projection A)) u := by
      change pullFamily base (moved.value ≫ (writtenDisplay (new A u)).projection) =
        pullFamily (pullFamily A (prior.value ≫ (writtenDisplay (old A)).projection)) u
      rw [moved.over, prior.over]
      exact (pullFamily_identity base).trans
        (congrArg (fun T => pullFamily T u) (pullFamily_identity A)).symm
    have valueEq : (readMember base moved.value).val = (pullMember u a).val :=
      (memberValues family transported).trans (congrArg (fun term => pullJudgment term u) (writtenMember_read A a))
    exact member_heq (congrArg (pullFamily base) (moved.over.trans result.over.symm))
      (valueEq.trans (writtenMember_read base (pullMember u a)).symm)

end
end SyntacticCwF.HoTTComprehension.Judgmental.Identities
