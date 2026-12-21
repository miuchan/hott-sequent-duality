import CubicalSignatureNativePrefixCellAttachment

namespace NatCubical.Glue.Sections.SignatureNativePushoutReadInjection

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixCellAttachment (pushout seed cell glue descend)

universe u

noncomputable section

variable {K A D E : Context.{u}} (guard : Map K D) (attaches : Map K A)
  (old : Map A E) (added : Map D E)
  (fits : attaches.thenMap old = guard.thenMap added)

private abbrev Off {d : Nat} (point : D.At d) : Prop :=
  ¬ ∃ wall : K.At d, guard.apply wall = point

private theorem cellOn {d : Nat} (wall : K.At d) :
    (cell guard attaches).apply (guard.apply wall) = (seed guard attaches).apply (attaches.apply wall) :=
  congrArg (fun map => map.apply wall) (glue guard attaches).symm

include fits in
private theorem valueOn {d : Nat} (wall : K.At d) :
    added.apply (guard.apply wall) = old.apply (attaches.apply wall) :=
  congrArg (fun map => map.apply wall) fits.symm

/-- A pushout name is injective when the old name is injective, the
    genuinely attached cubes are read injectively, and those cubes are
    distinguished from all old observations. Only actual guard
    identifications can then be lost. -/
theorem injective {d : Nat}
    (seed_reads : Function.Injective (@old.apply d))
    (cell_reads : ∀ {p q : D.At d}, Off guard p → Off guard q → added.apply p = added.apply q → p = q)
    (disjoint : ∀ (oldPoint : A.At d) {newPoint : D.At d}, Off guard newPoint →
      old.apply oldPoint ≠ added.apply newPoint) :
    Function.Injective (@(descend guard attaches old added fits).apply d) := by
  classical
  intro first next exact
  induction first using Quot.ind with
  | mk first =>
    induction next using Quot.ind with
    | mk next =>
      cases first with
      | inl first =>
        cases next with
        | inl next =>
          exact congrArg (seed guard attaches).apply (seed_reads exact)
        | inr next =>
          by_cases active : ∃ wall : K.At d, guard.apply wall = next
          · obtain ⟨wall, rfl⟩ := active
            exact (congrArg (seed guard attaches).apply (seed_reads (exact.trans (valueOn guard attaches old added fits wall)))).trans
              (cellOn guard attaches wall).symm
          · exact (disjoint first active exact).elim
      | inr first =>
        cases next with
        | inl next =>
          by_cases active : ∃ wall : K.At d, guard.apply wall = first
          · obtain ⟨wall, rfl⟩ := active
            exact (cellOn guard attaches wall).trans
              (congrArg (seed guard attaches).apply (seed_reads ((valueOn guard attaches old added fits wall).symm.trans exact)))
          · exact (disjoint next active exact.symm).elim
        | inr next =>
          by_cases firstActive : ∃ wall : K.At d, guard.apply wall = first
          · obtain ⟨wallFirst, rfl⟩ := firstActive
            by_cases nextActive : ∃ wall : K.At d, guard.apply wall = next
            · obtain ⟨wallNext, rfl⟩ := nextActive
              have same := seed_reads ((valueOn guard attaches old added fits wallFirst).symm.trans
                (exact.trans (valueOn guard attaches old added fits wallNext)))
              exact (cellOn guard attaches wallFirst).trans
                ((congrArg (seed guard attaches).apply same).trans (cellOn guard attaches wallNext).symm)
            · exact (disjoint (attaches.apply wallFirst) nextActive
                ((valueOn guard attaches old added fits wallFirst).symm.trans exact)).elim
          · by_cases nextActive : ∃ wall : K.At d, guard.apply wall = next
            · obtain ⟨wallNext, rfl⟩ := nextActive
              exact (disjoint (attaches.apply wallNext) firstActive
                ((valueOn guard attaches old added fits wallNext).symm.trans exact.symm)).elim
            · exact congrArg (cell guard attaches).apply (cell_reads firstActive nextActive exact)

end
end NatCubical.Glue.Sections.SignatureNativePushoutReadInjection
