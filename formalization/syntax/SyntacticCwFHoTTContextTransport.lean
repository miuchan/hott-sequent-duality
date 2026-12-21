import SyntacticCwFHoTTPathInduction
import SyntacticCwFHoTTEquivalence

namespace SyntacticCwF.HoTTComprehension.ContextTransport

open HoTTEquivalence (arrow arrow_formed arrow_substitute application application_typed identityFunction identityFunction_typed identityFunction_beta)
open HoTTJudgments (HasTerm TermEquality)
open HoTTRaw (Term)
open RawBinders (Expr)

variable {X Y : TelescopeContext} (P : ContextPath contexts X)

/-- Paths act on a dependent family by the product from its restriction
    at the first endpoint to its restriction at the second endpoint. -/
def motive (B : TypeAt X) : TypeAt P.total :=
  ⟨arrow (pullType B P.source).val (pullType B P.target).val,
    arrow_formed (pullType B P.source).property (pullType B P.target).property⟩

private theorem endpoint_at_diagonal (B : TypeAt X) (endpoint : Hom P.total X)
    (identityRead : thenDo P.refl endpoint = identity X) : pullType (pullType B endpoint) P.refl = B :=
  (pullType_comp B endpoint P.refl).trans ((congrArg (pullType B) identityRead).trans (pullType_identity B))

private theorem motive_at_diagonal (B : TypeAt X) : (pullType (motive P B) P.refl).val = arrow B.val B.val := by
  change (arrow (pullType B P.source).val (pullType B P.target).val).substitute P.refl.val = _
  rw [arrow_substitute]
  change arrow (pullType (pullType B P.source) P.refl).val (pullType (pullType B P.target) P.refl).val = _
  rw [endpoint_at_diagonal P B P.source P.refl_source, endpoint_at_diagonal P B P.target P.refl_target]

private def method (B : TypeAt X) : TermAt (pullType (motive P B) P.refl) :=
  ⟨identityFunction B.val, (motive_at_diagonal P B).symm ▸ identityFunction_typed B.property⟩

def function (elimination : PathElimination P) (B : TypeAt X) : TermAt (motive P B) :=
  elimination.fill (motive P B) (method P B)

/-- The computed function at reflexivity is the written identity. -/
theorem function_beta (elimination : PathElimination P) (B : TypeAt X) :
    TermEquality X.written ((function P elimination B).val.substitute P.refl.val) (identityFunction B.val) (arrow B.val B.val) := by
  have first := elimination.computes (motive P B) (method P B)
  change TermEquality X.written ((function P elimination B).val.substitute P.refl.val) (identityFunction B.val)
    (pullType (motive P B) P.refl).val at first
  rw [motive_at_diagonal] at first
  exact first

/-- Transport of a written element along a named contextual path. -/
def term (elimination : PathElimination P) (B : TypeAt X) (p : Hom Y P.total) (value : Term Y.size) : Term Y.size :=
  application (pullType B (thenDo p P.source)).val (pullType B (thenDo p P.target)).val
    ((function P elimination B).val.substitute p.val) value

theorem term_typed (elimination : PathElimination P) (B : TypeAt X) (p : Hom Y P.total) {value : Term Y.size}
    (checked : HasTerm Y.written value (pullType B (thenDo p P.source)).val) :
    HasTerm Y.written (term P elimination B p value) (pullType B (thenDo p P.target)).val := by
  have specialized := (function P elimination B).property.substitute p.property
  change HasTerm Y.written _ ((arrow (pullType B P.source).val (pullType B P.target).val).substitute p.val) at specialized
  have endpointRead (endpoint : Hom P.total X) : ((pullType B endpoint).val).substitute p.val =
      (pullType B (thenDo p endpoint)).val := congrArg Subtype.val (pullType_comp B endpoint p)
  rw [arrow_substitute, endpointRead P.source, endpointRead P.target] at specialized
  exact application_typed (pullType B (thenDo p P.source)).property
    (pullType B (thenDo p P.target)).property specialized checked

/-- Substitution through two prescribed endpoint maps has exactly the
    same written transport as first substituting the path and its value. -/
theorem term_pull {Z : TelescopeContext} (elimination : PathElimination P) (B : TypeAt X) (p : Hom Y P.total)
    (u : Hom Z Y) (value : Term Y.size) :
    (term P elimination B p value).substitute u.val = term P elimination B (thenDo u p) (value.substitute u.val) := by
  unfold term
  rw [HoTTEquivalence.application_substitute, Expr.substitute_comp]
  have same (endpoint : Hom P.total X) : ((pullType B (thenDo p endpoint)).val).substitute u.val =
      (pullType B (thenDo (thenDo u p) endpoint)).val :=
    congrArg Subtype.val ((pullType_comp B (thenDo p endpoint) u).trans
      (congrArg (pullType B) (contexts.assoc u p endpoint).symm))
  rw [same P.source, same P.target]
  rfl

/-- Transport along the written reflexivity map computes to the supplied
    element, using the path computation followed by the identity function's beta. -/
theorem beta (elimination : PathElimination P) (B : TypeAt X) {value : Term X.size} (checked : HasTerm X.written value B.val) :
    TermEquality X.written (term P elimination B P.refl value) value B.val := by
  have applied := TermEquality.applyFunction B.property (B.property.weaken B.property) (function_beta P elimination B) checked
  rw [HoTTRaw.weaken_termSection] at applied
  have source : thenDo P.refl P.source = identity X := P.refl_source
  have target : thenDo P.refl P.target = identity X := P.refl_target
  unfold term
  rw [source, target, pullType_identity]
  exact applied.trans (identityFunction_beta B.property checked)

/-- A reflexive path substituted from another context computes on any
    element in the reindexed family. The element need only exist in that context. -/
theorem beta_over (elimination : PathElimination P) (B : TypeAt X) (u : Hom Y X) {value : Term Y.size}
    (checked : HasTerm Y.written value (pullType B u).val) :
    TermEquality Y.written (term P elimination B (thenDo u P.refl) value) value (pullType B u).val := by
  have pulled := (function_beta P elimination B).substitute u.property
  rw [Expr.substitute_comp, HoTTEquivalence.identityFunction_substitute, arrow_substitute] at pulled
  let pulledB := pullType B u
  have applied := TermEquality.applyFunction pulledB.property (pulledB.property.weaken pulledB.property) pulled checked
  rw [HoTTRaw.weaken_termSection] at applied
  have endpointReads (endpoint : Hom P.total X) (same : thenDo P.refl endpoint = identity X) :
      thenDo (thenDo u P.refl) endpoint = u :=
    (contexts.assoc u P.refl endpoint).trans ((congrArg (thenDo u) same).trans (contexts.then_id u))
  unfold term
  rw [endpointReads P.source P.refl_source, endpointReads P.target P.refl_target]
  exact applied.trans (identityFunction_beta pulledB.property checked)

end SyntacticCwF.HoTTComprehension.ContextTransport
