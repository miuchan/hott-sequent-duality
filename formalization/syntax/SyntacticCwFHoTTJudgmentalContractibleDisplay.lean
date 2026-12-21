import SyntacticCwFHoTTJudgmentalDisplays

namespace SyntacticCwF.HoTTComprehension.Judgmental

open HoTTJudgments (HasTerm substitute_identityType)
open RawBinders (Expr)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.OperationalHypercovers (Pullback)

variable {Γ Δ X : TelescopeContext}

/-- Compare the relative written path with the absolute path at its
    two original endpoints, using the checked computation of reflexivity. -/
theorem absolute_of_relative {P : ContextPath HoTTComprehension.contexts X}
    (induction : PathElimination P) {a b : Arrow Δ X}
    (same : (mapContextPath P).Rel a b) : (contextualPath X).Rel a b := by
  let relative := mapContextPath P
  let absolute := contextualPath X
  let diagonal := absolute.refl
  obtain ⟨read, atSource, atTarget⟩ := same
  obtain ⟨whole, _, atLeft, atRight⟩ := extendContextPath actualEndpointLimit relative.refl
    (reflexivity_liftsWritten induction) relative.source relative.target diagonal
    (absolute.refl_source.trans relative.refl_source.symm)
    (absolute.refl_target.trans relative.refl_target.symm)
  exact ⟨comp read whole,
    (category.assoc read whole absolute.source).trans ((congrArg (comp read) atLeft).trans atSource),
    (category.assoc read whole absolute.target).trans ((congrArg (comp read) atRight).trans atTarget)⟩

/-- The path from the specified centre to the actual newest variable. -/
def contractionType (A : TypeAt Γ) (centre : TermAt A) : TypeAt (extend A) :=
  ⟨HoTTRaw.identity (pullType A (project A)).val (pullTerm (project A) centre).val (.var 0),
    .identity (pullType A (project A)).property (pullTerm (project A) centre).property (by
      change HasTerm (extend A).written (.var 0) (A.val.substitute (RawBinders.Substitution.projection Γ.size))
      rw [HoTTJudgments.substitute_projection]
      exact .var 0 (extend A).formed)⟩

/-- A checked centre and a checked term contracting a fresh member in
    the same fibre. No selection of arbitrary fibre homotopies is needed. -/
structure DisplayContraction (A : TypeAt Γ) where
  centre : TermAt A
  contracts : TermAt (contractionType A centre)

namespace DisplayContraction

variable {A : TypeAt Γ} (data : DisplayContraction A)

/-- Fibrewise contractibility reindexes along any typed substitution,
    by substitution of the actual centre and contraction terms. -/
def pull (f : Hom Δ Γ) : DisplayContraction (pullType A f) := by
  let lifted := liftDisplay A f
  let moved := pullType A f
  have square : thenDo lifted (project A) = thenDo (project moved) f :=
    liftDisplay_project A f
  have readsType : pullType (pullType A (project A)) lifted = pullType moved (project moved) :=
    (pullType_comp A (project A) lifted).trans ((congrArg (pullType A) square).trans (pullType_comp A f (project moved)).symm)
  have readsCentre : ((pullTerm (project A) data.centre).val.substitute lifted.val) =
      (pullTerm (project moved) (pullTerm f data.centre)).val := by
    change (data.centre.val.substitute (project A).val).substitute lifted.val =
      (data.centre.val.substitute f.val).substitute (project moved).val
    rw [Expr.substitute_comp, Expr.substitute_comp]
    exact congrArg (fun u : Hom (extend moved) Γ => data.centre.val.substitute u.val) square
  have variable_read : lifted.val 0 = .var 0 := rfl
  have code : pullType (contractionType A data.centre) lifted =
      contractionType moved (pullTerm f data.centre) := by
    apply Subtype.ext
    change (HoTTRaw.identity (pullType A (project A)).val (pullTerm (project A) data.centre).val (.var 0)).substitute lifted.val =
      HoTTRaw.identity (pullType moved (project moved)).val (pullTerm (project moved) (pullTerm f data.centre)).val (.var 0)
    rw [substitute_identityType, readsCentre]
    change HoTTRaw.identity (pullType (pullType A (project A)) lifted).val
      (pullTerm (project moved) (pullTerm f data.centre)).val (lifted.val 0) = _
    rw [congrArg Subtype.val readsType]
    exact congrArg (HoTTRaw.identity (pullType moved (project moved)).val (pullTerm (project moved) (pullTerm f data.centre)).val)
      variable_read
  exact ⟨pullTerm f data.centre, code ▸ pullTerm lifted data.contracts⟩

/-- The original centre as a strict section of the written projection. -/
def sectionMap : Hom Γ (extend A) :=
  pair A (identity Γ)
    ⟨data.centre.val, (congrArg Subtype.val (pullType_identity A)).symm ▸ data.centre.property⟩

theorem section_over : thenDo data.sectionMap (project A) = identity Γ :=
  pair_project A _ _

private theorem centred_endpoint_base :
    thenDo (thenDo (project A) data.sectionMap) (project A) =
      thenDo (identity (extend A)) (project A) :=
  (contexts.assoc _ _ _).trans ((congrArg (thenDo (project A)) data.section_over).trans
    ((contexts.then_id _).trans (contexts.id_then _).symm))

/-- The actual relative `J` tuple between the chosen centre and generic
    point, whose base substitution is unchanged. -/
def relativeTuple : Hom (extend A) (relativePath A).total := by
  let left := thenDo (project A) data.sectionMap
  let right := identity (extend A)
  let named := endpointPair A left right data.centred_endpoint_base
  have base : thenDo left (project A) = project A :=
    data.centred_endpoint_base.trans (contexts.id_then _)
  have lastLeft : left.val 0 = (pullTerm (project A) data.centre).val := rfl
  have lastRight : right.val 0 = .var 0 := rfl
  have namedType : pullType (pathType A) named = contractionType A data.centre := by
    apply Subtype.ext
    change (pullType (pathType A) named).val =
      HoTTRaw.identity (pullType A (project A)).val (pullTerm (project A) data.centre).val (.var 0)
    rw [pathType_paired A left right data.centred_endpoint_base, base, lastLeft, lastRight]
  exact pair (pathType A) named (namedType.symm ▸ data.contracts)

theorem relativeTuple_source :
    thenDo data.relativeTuple (relativePath A).source = thenDo (project A) data.sectionMap :=
  by
    let left := thenDo (project A) data.sectionMap
    let right := identity (extend A)
    let names := endpointPair A left right data.centred_endpoint_base
    have readsPrefix : thenDo data.relativeTuple (project (pathType A)) = names := pair_project _ _ _
    exact (contexts.assoc _ _ _).symm.trans
      ((congrArg (fun g => thenDo g (leftEndpoint A)) readsPrefix).trans
        (endpointPair_left A left right data.centred_endpoint_base))

theorem relativeTuple_target : thenDo data.relativeTuple (relativePath A).target = identity (extend A) :=
  by
    let left := thenDo (project A) data.sectionMap
    let right := identity (extend A)
    let names := endpointPair A left right data.centred_endpoint_base
    have readsPrefix : thenDo data.relativeTuple (project (pathType A)) = names := pair_project _ _ _
    exact (contexts.assoc _ _ _).symm.trans
      ((congrArg (fun g => thenDo g (rightEndpoint A)) readsPrefix).trans
        (endpointPair_right A left right data.centred_endpoint_base))

include data in
/-- A checked fibrewise contraction exhibits the original projection
    as a whole-context homotopy equivalence. -/
theorem weak : Weak (classOf (project A)) := by
  have relative : (mapContextPath (relativePath A)).Rel
      (comp (classOf (project A)) (classOf data.sectionMap)) (category.id (extend A)) :=
    ⟨classOf data.relativeTuple, congrArg classOf data.relativeTuple_source, congrArg classOf data.relativeTuple_target⟩
  have over : comp (classOf data.sectionMap) (classOf (project A)) = category.id Γ :=
    congrArg classOf data.section_over
  exact ⟨classOf data.sectionMap, absolute_of_relative (relativeElimination A) relative,
    over ▸ (contextualPath Γ).reflexive (category.id Γ)⟩

include data in
/-- In particular every written reindexing is weak. This covers all
    quotient substitutions by taking a written representative. -/
theorem pulled_weak (f : Arrow Δ Γ) : Weak (classOf (project (pullType A (representative f)))) :=
  (data.pull (representative f)).weak

include data in
/-- Every pullback of the original projection is weak, using the
    actual comparison of its two original quotient legs. -/
theorem pullback_weak (f : Arrow Δ Γ) (square : Pullback (D := category) f (classOf (project A))) :
    Weak square.left := by
  let written := displayPullback A (representative f)
  have weakProjection : Weak written.left := data.pulled_weak f
  have transport (u : Arrow Δ Γ) (same : classOf (representative f) = u) :
      ∃ pulled : Pullback (D := category) u (classOf (project A)), Weak pulled.left := by
    subst u
    exact ⟨written, weakProjection⟩
  obtain ⟨selected, selectedWeak⟩ := transport f (classOf_representative f)
  let compared := comparePullbacks square selected
  have composed : Weak (comp compared.forward selected.left) :=
    (weak_two_of_three compared.forward selected.left).1
      (actualContextualPathObjects.weak_of_iso compared.inverse) selectedWeak
  have reads : comp compared.forward selected.left = square.left := compared.readsLeft
  exact reads ▸ composed

end DisplayContraction
end SyntacticCwF.HoTTComprehension.Judgmental
