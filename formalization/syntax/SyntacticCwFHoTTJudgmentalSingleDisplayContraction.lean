import SyntacticCwFHoTTSectionTransport
import SyntacticCwFHoTTJudgmentalContractibleDisplay
import SyntacticCwFHoTTJudgmentalDisplaySections

namespace SyntacticCwF.HoTTComprehension.SectionTransport

open HoTTJudgments (HasTerm TermEquality TypeEquality substitute_identityType weaken)
open RawBinders (Expr Substitution)
open HoTTRaw (Term)

variable {Γ Y : TelescopeContext} (P : ContextPath contexts Γ)
  (elimination : PathElimination P) (A : TypeAt Γ)

/-- Transport of a fixed contextual path respects judgmental equality
    of its argument at the actual lower endpoint. -/
theorem argument_congr (q : Hom Y P.total) {a b : Term Y.size}
    (left : HasTerm Y.written a (pullType A (thenDo q P.source)).val)
    (right : HasTerm Y.written b (pullType A (thenDo q P.source)).val)
    (same : TermEquality Y.written a b (pullType A (thenDo q P.source)).val) :
    TermEquality Y.written (ContextTransport.term P elimination A q a)
      (ContextTransport.term P elimination A q b) (pullType A (thenDo q P.target)).val := by
  let B := pullType A (thenDo q P.source)
  let C := pullType A (thenDo q P.target)
  have specialised := (ContextTransport.function P elimination A).property.substitute q.property
  change HasTerm Y.written _ ((HoTTEquivalence.arrow (pullType A P.source).val (pullType A P.target).val).substitute q.val)
    at specialised
  have endpointRead (side : Hom P.total Γ) : (pullType A side).val.substitute q.val = (pullType A (thenDo q side)).val :=
    congrArg Subtype.val (pullType_comp A side q)
  rw [HoTTEquivalence.arrow_substitute, endpointRead P.source, endpointRead P.target] at specialised
  exact .applicationCongr (.refl B.property) (.refl (C.property.weaken B.property))
    (.refl specialised) same (ContextTransport.term_typed P elimination A q left)
    (ContextTransport.term_typed P elimination A q right)

/-- Two paths out of the same written point determine a path between
    their upper endpoints. This is transport in the family
    `z ↦ Id(z,c)` along the first whole identity. -/
def compareEndpoints (B : TypeAt Y) {u v w : TermAt B}
    (left : HasTerm Y.written (α : Term Y.size) (HoTTRaw.identity B.val u.val v.val))
    (right : HasTerm Y.written (β : Term Y.size) (HoTTRaw.identity B.val u.val w.val)) :
    { result : Term Y.size // HasTerm Y.written result (HoTTRaw.identity B.val v.val w.val) } := by
  let r : Hom Y (relativePath B).total :=
    ⟨HoTTJudgments.identityArguments u.val v.val α,
      HoTTJudgments.identityArguments_typed Y.formed B.property u.property v.property left⟩
  let C : TypeAt (extend B) :=
    ⟨HoTTRaw.identity (weaken B.val) (.var 0) (weaken w.val),
      .identity (B.property.weaken B.property) (.var 0 (extend B).formed) (w.property.weaken B.property)⟩
  have firstRead : (pullType C (thenDo r (relativePath B).source)).val = HoTTRaw.identity B.val u.val w.val := by
    change (HoTTRaw.identity (weaken B.val) (.var 0) (weaken w.val)).substitute (Substitution.termSection u.val) = _
    rw [substitute_identityType, HoTTRaw.weaken_termSection, HoTTRaw.weaken_termSection]
    rfl
  have lastRead : (pullType C (thenDo r (relativePath B).target)).val = HoTTRaw.identity B.val v.val w.val := by
    have targetRead : (thenDo r (relativePath B).target).val = Substitution.termSection v.val := by
      funext i
      exact Fin.cases rfl (fun _ => rfl) i
    change (HoTTRaw.identity (weaken B.val) (.var 0) (weaken w.val)).substitute (thenDo r (relativePath B).target).val = _
    rw [targetRead, substitute_identityType, HoTTRaw.weaken_termSection, HoTTRaw.weaken_termSection]
    rfl
  exact ⟨ContextTransport.term (relativePath B) (relativeElimination B) C r β,
    lastRead ▸ ContextTransport.term_typed (relativePath B) (relativeElimination B) C r (firstRead.symm ▸ right)⟩

end SyntacticCwF.HoTTComprehension.SectionTransport

namespace SyntacticCwF.HoTTComprehension.Judgmental.SingleDisplayContraction

open HoTTJudgments (HasTerm TermEquality TypeEquality substitute_identityType)
open RawBinders (Expr)
open PathExtension (TransportRule proofType previousPath lowerMember upperMember leftRead rightRead oldPath rightBase)
open HoTTRaw (Term)

variable {Γ Y : TelescopeContext} (P : ContextPath contexts Γ)
  (A : TypeAt Γ) (transport : TransportRule P A)

/-- The original last coordinate of an extended path has the
    transported first endpoint and its actual second endpoint. -/
theorem lastProof (q : Hom Y (PathExtension.extended P A transport).total) :
    HasTerm Y.written (member (proofType P A transport) q).val
      (HoTTRaw.identity (pullType A (thenDo (thenDo q (previousPath P A transport)) P.target)).val
        (transport.term (thenDo q (previousPath P A transport))
          (member A (thenDo q (PathExtension.source P A transport))).val)
        (member A (thenDo q (PathExtension.target P A transport))).val) := by
  let proof := project (proofType P A transport)
  let p := thenDo q proof
  let named := thenDo q (previousPath P A transport)
  let first := member A (thenDo q (PathExtension.source P A transport))
  let next := member A (thenDo q (PathExtension.target P A transport))
  have namedRead : thenDo p (oldPath P A) = named := contexts.assoc q proof (oldPath P A)
  have lastFamily : pullType (pullType A (rightBase P A)) p = pullType A (thenDo named P.target) :=
    (pullType_comp A (rightBase P A) p).trans
      (congrArg (pullType A) ((contexts.assoc p (oldPath P A) P.target).symm.trans
        (congrArg (fun r => thenDo r P.target) namedRead)))
  have firstRead : (lowerMember P A).val.substitute p.val = first.val :=
    (Expr.substitute_comp proof.val q.val (lowerMember P A).val).symm
  have nextRead : (upperMember P A).val.substitute p.val = next.val :=
    (Expr.substitute_comp proof.val q.val (upperMember P A).val).symm
  have typed := (member (proofType P A transport) q).property
  change HasTerm Y.written (member (proofType P A transport) q).val
    ((HoTTRaw.identity (pullType A (rightBase P A)).val
      (transport.term (oldPath P A) (lowerMember P A).val) (upperMember P A).val).substitute p.val) at typed
  have moved : (transport.term (oldPath P A) (lowerMember P A).val).substitute p.val =
      transport.term named first.val :=
    (transport.natural (oldPath P A) p (lowerMember P A).val).trans
      ((congrArg (fun f => transport.term f ((lowerMember P A).val.substitute p.val)) namedRead).trans
        (congrArg (transport.term named) firstRead))
  have readType : (pullType A (rightBase P A)).val.substitute p.val = (pullType A (thenDo named P.target)).val :=
    congrArg Subtype.val lastFamily
  rw [substitute_identityType, readType, moved, nextRead] at typed
  exact typed


section SectionContraction

variable (A : TypeAt Γ)

/-- The selected written section has its original base coordinates
    strictly, with the only new coordinate the checked section term. -/
def writtenSection (a : TermAt A) : Hom Γ (extend A) :=
  pair A (identity Γ) ⟨a.val, congrArg Subtype.val (pullType_identity A).symm ▸ a.property⟩

theorem writtenSection_over (a : TermAt A) :
    thenDo (writtenSection A a) (project A) = identity Γ :=
  pair_project A _ _

/-- Represent a judgmentally split projection by a written section
    with exactly its original base and new checked coordinate. -/
theorem normalizeSection (s : Arrow Γ (extend A))
    (over : comp s (classOf (project A)) = category.id Γ) :
    ∃ a : TermAt A, classOf (writtenSection A a) = s := by
  let old := representative s
  let oldBase := thenDo old (project A)
  have baseQuotient : classOf oldBase = category.id Γ :=
    (congrArg (fun t => comp t (classOf (project A))) (classOf_representative s)).trans over
  have base := class_eq_iff.mp baseQuotient.symm
  let found := member A old
  have converted := found.property.convert (base.typeEquality A).symm
  let a : TermAt A := ⟨found.val, congrArg Subtype.val (pullType_identity A) ▸ converted⟩
  have bases : CoordinatesEqual (thenDo (writtenSection A a) (project A)) oldBase :=
    (writtenSection_over A a).symm ▸ base
  have payload : TermEquality Γ.written (member A (writtenSection A a)).val found.val
      (pullType A (thenDo (writtenSection A a) (project A))).val := by
    have familyRead := congrArg (fun f => (pullType A f).val) (writtenSection_over A a)
    change TermEquality Γ.written found.val found.val (pullType A (thenDo (writtenSection A a) (project A))).val
    exact Eq.mp (congrArg (TermEquality Γ.written found.val found.val) familyRead.symm) (.refl converted)
  exact ⟨a, (class_eq_iff.mpr (CoordinatesEqual.extension_ext A bases payload)).trans (classOf_representative s)⟩

/-- A homotopy from the normalized section followed by projection to
    the identity has a genuine same-fibre contraction. Its old
    contextual path may be an arbitrary loop. -/
theorem fromSectionPath (a : TermAt A)
    (homotopy : (contextualPath (extend A)).Rel
      (comp (classOf (project A)) (classOf (writtenSection A a))) (category.id (extend A))) :
    Nonempty (DisplayContraction A) := by
  let E := extend A
  let base := project A
  let older := contextInduction Γ
  let P := older.path
  let elimination := older.eliminate
  let T := PathExtension.transportFromElimination P A elimination
  obtain ⟨whole, wholeLower, wholeUpper⟩ := homotopy
  let raw : Hom E (PathExtension.extended P A T).total := representative whole
  have rawReads : classOf raw = whole := classOf_representative whole
  let left := thenDo raw (PathExtension.source P A T)
  let right := thenDo raw (PathExtension.target P A T)
  have leftEq : CoordinatesEqual left (thenDo base (writtenSection A a)) := by
    apply class_eq_iff.mp
    exact (congrArg (fun f => comp f (classOf (PathExtension.source P A T))) rawReads).trans wholeLower
  have rightEq : CoordinatesEqual right (identity E) := by
    apply class_eq_iff.mp
    exact (congrArg (fun f => comp f (classOf (PathExtension.target P A T))) rawReads).trans wholeUpper
  let q := thenDo raw (previousPath P A T)
  let u := thenDo q P.source
  let v := thenDo q P.target
  have onLower : thenDo left base = u :=
    (contexts.assoc raw _ base).trans
      ((congrArg (thenDo raw) (PathExtension.source_over P A T)).trans (contexts.assoc raw _ P.source).symm)
  have onUpper : thenDo right base = v :=
    (contexts.assoc raw _ base).trans
      ((congrArg (thenDo raw) (PathExtension.target_over P A T)).trans (contexts.assoc raw _ P.target).symm)
  have sectionBase : thenDo (thenDo base (writtenSection A a)) base = base :=
    (contexts.assoc _ _ _).trans
      ((congrArg (thenDo base) (writtenSection_over A a)).trans (contexts.then_id base))
  have lowerBaseEq : CoordinatesEqual u base := by
    have projected := leftEq.postcompose base
    rw [onLower, sectionBase] at projected
    exact projected
  have upperBaseEq : CoordinatesEqual v base := by
    have projected := rightEq.postcompose base
    have identityRead : thenDo (identity E) base = base := contexts.id_then base
    rw [onUpper, identityRead] at projected
    exact projected
  let first := member A left
  let next := member A right
  let upstairs := pullType A v
  have firstAt : HasTerm E.written first.val (pullType A u).val :=
    congrArg (fun f => (pullType A f).val) onLower ▸ first.property
  have nextAt : HasTerm E.written next.val upstairs.val :=
    congrArg (fun f => (pullType A f).val) onUpper ▸ next.property
  have endpointEq : TermEquality E.written first.val (pullTerm base a).val (pullType A u).val := by
    have exposed := leftEq.member_congr A
    have firstRead : (member A (thenDo base (writtenSection A a))).val = (pullTerm base a).val := rfl
    change TermEquality E.written first.val (member A (thenDo base (writtenSection A a))).val
      (pullType A (thenDo left base)).val at exposed
    rw [firstRead] at exposed
    exact congrArg (fun f => (pullType A f).val) onLower ▸ exposed
  have lowerTermEq : TermEquality E.written first.val (pullTerm u a).val (pullType A u).val :=
    endpointEq.trans (lowerBaseEq.termEquality a).symm
  have newestEq : TermEquality E.written next.val (.var 0) upstairs.val := by
    have exposed := rightEq.member_congr A
    change TermEquality E.written next.val (.var 0) (pullType A (thenDo right base)).val at exposed
    exact congrArg (fun f => (pullType A f).val) onUpper ▸ exposed
  have newestAtBase : HasTerm E.written (.var 0) (pullType A base).val := by
    change HasTerm E.written (.var 0) (A.val.substitute (RawBinders.Substitution.projection Γ.size))
    rw [HoTTJudgments.substitute_projection]
    exact .var 0 E.formed
  let endOne := pullTerm v a
  let endTwo : TermAt upstairs := ⟨.var 0, newestAtBase.convert (upperBaseEq.typeEquality A).symm⟩
  let shared : TermAt upstairs :=
    ⟨ContextTransport.term P elimination A q (pullTerm u a).val,
      ContextTransport.term_typed P elimination A q (pullTerm u a).property⟩
  have compared : TermEquality E.written
      (ContextTransport.term P elimination A q first.val) shared.val upstairs.val :=
    SectionTransport.argument_congr P elimination A q firstAt (pullTerm u a).property lowerTermEq
  let originalProof := member (proofType P A T) raw
  have path : HasTerm E.written originalProof.val (HoTTRaw.identity upstairs.val shared.val endTwo.val) :=
    (lastProof P A T raw).convert (.identityCongr (.refl upstairs.property) compared newestEq)
  have overSection := SectionTransport.action P elimination A a q
  let joined := SectionTransport.compareEndpoints upstairs (u := shared) (v := endOne) (w := endTwo)
    overSection.property path
  have endRead : TypeEquality E.written (HoTTRaw.identity upstairs.val endOne.val endTwo.val)
      (contractionType A a).val :=
    .identityCongr (upperBaseEq.typeEquality A) (upperBaseEq.termEquality a) (.refl endTwo.property)
  exact ⟨⟨a, ⟨joined.val, joined.property.convert endRead⟩⟩⟩

private def projectionDisplay : PresentedDisplay (classOf (project A)) :=
  let E := extend A
  let display : Telescope comprehension Γ E :=
    @Telescope.snoc comprehension Γ Γ .empty A
  ⟨E, display, category.id E, ⟨category.id E, category.id_then _, category.id_then _⟩,
    (category.id_then (classOf display.projection)).trans (congrArg classOf (contexts.then_id (project A)))⟩

/-- The actual whole-context weak equivalence of a written display
    projection implies a typed contraction of its generic fibre. -/
theorem ofWeak (weak : Weak (classOf (project A))) : Nonempty (DisplayContraction A) := by
  let E := extend A
  let p := classOf (project A)
  obtain ⟨s, strict⟩ := (projectionDisplay A).section_of_weak weak
  obtain ⟨a, reads⟩ := normalizeSection A s strict
  obtain ⟨inverse, contraction, _⟩ := weak
  have onSection : (contextualPath E).Rel (comp s (comp p inverse)) (comp s (category.id E)) :=
    (contextualPath E).precompose s contraction
  have first : comp s (comp p inverse) = inverse :=
    (category.assoc s p inverse).symm.trans ((congrArg (fun r => comp r inverse) strict).trans (category.id_then inverse))
  have next : comp s (category.id E) = s := category.then_id s
  rw [first, next] at onSection
  have agrees : (contextualPath E).Rel (comp p s) (comp p inverse) :=
    (contextualPath E).precompose p (actualContextualPathObjects.reverse onSection)
  have after : (contextualPath E).Rel (comp p s) (category.id E) :=
    actualContextualPathObjects.concatenate agrees contraction
  rw [← reads] at after
  exact fromSectionPath A a after

/-- Weak written display projections stay weak under all actual
    quotient pullbacks. -/
theorem pullbackWeakOfWeak (weak : Weak (classOf (project A))) (f : Arrow Y Γ)
    (square : NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.OperationalHypercovers.Pullback
      (D := category) f (classOf (project A))) : Weak square.left := by
  obtain ⟨contraction⟩ := ofWeak A weak
  exact contraction.pullback_weak f square

end SectionContraction

end SyntacticCwF.HoTTComprehension.Judgmental.SingleDisplayContraction
