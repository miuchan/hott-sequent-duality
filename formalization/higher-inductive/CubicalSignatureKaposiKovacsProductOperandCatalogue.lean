import CubicalSignatureKaposiKovacsPairedProductTails

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsProductOperandCatalogue

open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsPairedProductTails (Related TailChart)

universe u

noncomputable section

variable {old next : Scope.{u}}

/-- The actual native key tested by the source-operand search. The
    historical product is observed at its selected substitution. -/
abbrev operandCode (entry : Host.ComputedProductProvenance old) : Map old.total russellUniverse.{u} :=
  entry.head.substitution.thenMap entry.head.product.form.name

theorem related_code {change : Map next.total old.total} {before : Host.ComputedProductProvenance old}
    {after : Host.ComputedProductProvenance next} (compared : Related change before after) :
    operandCode after = change.thenMap (operandCode before) := by
  obtain ⟨head, _⟩ := compared
  exact (after.head.product.form_reindex after.head.substitution).symm.trans
    (head.normalized.code.symm.trans
      (((before.head.product.reindex before.head.substitution).form_reindex change).trans
        (congrArg change.thenMap (before.head.product.form_reindex before.head.substitution))))

/-- Each catalogue entry contains the complete native head, historical
    substitution and remaining tail at its exact normalized code. -/
structure Catalogue (scope : Scope.{u}) where
  read : Map scope.total russellUniverse.{u} → Option (Host.ComputedProductProvenance scope)
  exact : ∀ {code entry}, read code = some entry → operandCode entry = code

namespace Catalogue

variable (catalogue : Catalogue next)

def Registered (entry : Host.ComputedProductProvenance next) : Prop :=
  catalogue.read (operandCode entry) = some entry

theorem Registered.same {first later : Host.ComputedProductProvenance next}
    (before : catalogue.Registered first) (after : catalogue.Registered later)
    (sameCode : operandCode first = operandCode later) : first = later := by
  exact Option.some.inj (before.symm.trans ((congrArg catalogue.read sameCode).trans after))

/-- A newly eligible earlier candidate at the reindexed key automatically
    carries the complete comparison of the registered transported operand. -/
theorem related_of_collision {change : Map next.total old.total}
    {before : Host.ComputedProductProvenance old} {expected competing : Host.ComputedProductProvenance next}
    (compared : Related change before expected)
    (registered : catalogue.Registered expected) (gained : catalogue.Registered competing)
    (hit : operandCode competing = change.thenMap (operandCode before)) :
    Related change before competing :=
  (Registered.same catalogue registered gained ((related_code compared).trans hit.symm)) ▸ compared

/-- Registration of actual operand reads on a class of candidate
    source expressions lets the search use the same certificate at every
    competing position. -/
def Tracks (host : Host.{u}) (candidates : RawTerm → Prop) : Prop :=
  ∀ {written entry}, candidates written →
    RawTerm.readComputedProductProvenance host next written = some entry → catalogue.Registered entry

theorem Tracks.related_of_collision {host : Host.{u}} {candidates : RawTerm → Prop}
    (tracking : catalogue.Tracks host candidates) {change : Map next.total old.total}
    {before : Host.ComputedProductProvenance old} {expected competing : Host.ComputedProductProvenance next}
    {written other : RawTerm}
    (compared : Related change before expected)
    (retained : candidates written) (retainedAt : RawTerm.readComputedProductProvenance host next written = some expected)
    (chosen : candidates other) (chosenAt : RawTerm.readComputedProductProvenance host next other = some competing)
    (hit : operandCode competing = change.thenMap (operandCode before)) :
    Related change before competing :=
  catalogue.related_of_collision compared (tracking retained retainedAt) (tracking chosen chosenAt) hit

end Catalogue

/-- A terminal tail cannot be identified with one that retains another
    actual cut, even if the two native heads are the same. -/
theorem next_not_last {before : Host.ComputedProductProvenance old}
    {after : Host.ComputedProductProvenance next} {change : Map next.total old.total}
    {body : SignatureExternalProducts.Product before.head.product.domain.family.total}
    {formed : body.form.name = before.head.product.body.name} {rest : Host.ProductTail body}
    (firstTail : before.tail = .next body formed rest) (nextTail : after.tail = .last) :
    ¬ Related change before after := by
  rintro ⟨head, tails⟩
  rw [firstTail, nextTail] at tails
  cases tails

end
end NatCubical.Glue.Sections.SignatureKaposiKovacsProductOperandCatalogue
