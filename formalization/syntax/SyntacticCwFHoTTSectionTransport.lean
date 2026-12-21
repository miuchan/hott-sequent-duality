import SyntacticCwFHoTTContextTransport

namespace SyntacticCwF.HoTTComprehension.SectionTransport

open HoTTJudgments (HasTerm TermEquality TypeEquality substitute_identityType)
open RawBinders (Expr)

variable {Γ Y Z : TelescopeContext} (P : ContextPath contexts Γ)
  (elimination : PathElimination P) (A : TypeAt Γ) (a : TermAt A)

/-- The specified identity compares transport of the section at the
    lower endpoint with the same section at the upper endpoint. -/
def result (p : Hom Y P.total) : TypeAt Y :=
  let left := pullTerm (thenDo p P.source) a
  let right := pullTerm (thenDo p P.target) a
  let family := pullType A (thenDo p P.target)
  let moved := ContextTransport.term P elimination A p left.val
  ⟨HoTTRaw.identity family.val moved right.val,
    .identity family.property (ContextTransport.term_typed P elimination A p left.property) right.property⟩

/-- The result of a named path reindexes with the section, its two
    endpoints and the original transport term. -/
theorem result_pull (p : Hom Y P.total) (u : Hom Z Y) :
    pullType (result P elimination A a p) u = result P elimination A a (thenDo u p) := by
  let initial := thenDo p P.source
  let final := thenDo p P.target
  let combined := thenDo u p
  have familyRead : pullType (pullType A final) u = pullType A (thenDo combined P.target) :=
    (pullType_comp A final u).trans (congrArg (pullType A) (contexts.assoc u p P.target).symm)
  have memberRead (side : Hom P.total Γ) :
      (a.val.substitute (thenDo p side).val).substitute u.val =
        a.val.substitute (thenDo combined side).val :=
    (Expr.substitute_comp (thenDo p side).val u.val a.val).trans
      (congrArg (fun f : Hom Z Γ => a.val.substitute f.val) (contexts.assoc u p side).symm)
  have transported := (ContextTransport.term_pull P elimination A p u (a.val.substitute initial.val)).trans
    (congrArg (ContextTransport.term P elimination A combined) (memberRead P.source))
  apply Subtype.ext
  change (HoTTRaw.identity (pullType A final).val
    (ContextTransport.term P elimination A p (a.val.substitute initial.val)) (a.val.substitute final.val)).substitute u.val =
    HoTTRaw.identity (pullType A (thenDo combined P.target)).val
      (ContextTransport.term P elimination A combined (a.val.substitute (thenDo combined P.source).val))
      (a.val.substitute (thenDo combined P.target).val)
  rw [substitute_identityType, transported, memberRead P.target]
  exact congrArg (fun t => HoTTRaw.identity t
    (ContextTransport.term P elimination A combined (a.val.substitute (thenDo combined P.source).val))
    (a.val.substitute (thenDo combined P.target).val)) (congrArg Subtype.val familyRead)

private theorem at_identity (p : Hom Y P.total) :
    pullType (result P elimination A a (identity P.total)) p = result P elimination A a p :=
  (result_pull P elimination A a (identity P.total) p).trans
    (congrArg (result P elimination A a) (contexts.then_id p))

private theorem member_refl (side : Hom P.total Γ) (read : thenDo P.refl side = identity Γ) :
    (a.val.substitute (thenDo P.refl side).val) = a.val :=
  (congrArg (fun f : Hom Γ Γ => a.val.substitute f.val) read).trans (Expr.substitute_identity a.val)

private theorem result_refl :
    (result P elimination A a P.refl).val =
      HoTTRaw.identity A.val (ContextTransport.term P elimination A P.refl a.val) a.val := by
  have familyRead : (pullType A (thenDo P.refl P.target)).val = A.val :=
    congrArg Subtype.val ((congrArg (pullType A) P.refl_target).trans (pullType_identity A))
  have firstRead := member_refl P A a P.source P.refl_source
  have finalRead := member_refl P A a P.target P.refl_target
  change HoTTRaw.identity (pullType A (thenDo P.refl P.target)).val
    (ContextTransport.term P elimination A P.refl (a.val.substitute (thenDo P.refl P.source).val))
    (a.val.substitute (thenDo P.refl P.target).val) = _
  rw [firstRead, finalRead, familyRead]

private def method : TermAt (pullType (result P elimination A a (identity P.total)) P.refl) := by
  refine ⟨HoTTRaw.refl A.val a.val, ?_⟩
  have reads := (congrArg Subtype.val (at_identity P elimination A a P.refl)).trans (result_refl P elimination A a)
  rw [reads]
  exact (HasTerm.refl A.property a.property).convert
    (.identityLeft A.property (ContextTransport.beta P elimination A a.property).symm a.property)

private def generic : TermAt (result P elimination A a (identity P.total)) :=
  elimination.fill (result P elimination A a (identity P.total)) (method P elimination A a)

/-- The actual dependent action of a section along any named
    contextual path, computed by contextual path induction. -/
def action (p : Hom Y P.total) : TermAt (result P elimination A a p) :=
  ⟨(generic P elimination A a).val.substitute p.val,
    congrArg Subtype.val (at_identity P elimination A a p) ▸ (generic P elimination A a).property.substitute p.property⟩

/-- The action term has an exact substitution equation. -/
theorem action_pull (p : Hom Y P.total) (u : Hom Z Y) :
    (action P elimination A a p).val.substitute u.val =
      (action P elimination A a (thenDo u p)).val :=
  Expr.substitute_comp p.val u.val (generic P elimination A a).val

/-- At the original reflexivity substitution, the section action
    computes to the original reflexivity term at the section. -/
theorem action_refl :
    TermEquality Γ.written (action P elimination A a P.refl).val (HoTTRaw.refl A.val a.val)
      (result P elimination A a P.refl).val := by
  have computes := elimination.computes (result P elimination A a (identity P.total)) (method P elimination A a)
  change TermEquality Γ.written ((generic P elimination A a).val.substitute P.refl.val)
    (HoTTRaw.refl A.val a.val) (pullType (result P elimination A a (identity P.total)) P.refl).val at computes
  rw [at_identity P elimination A a P.refl] at computes
  exact computes

end SyntacticCwF.HoTTComprehension.SectionTransport
