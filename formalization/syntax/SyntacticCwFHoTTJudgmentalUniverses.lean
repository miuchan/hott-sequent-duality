import SyntacticCwFHoTTDependentIdentity
import SyntacticCwFHoTTJudgmentalProducts
import SyntacticCwFHoTTJudgmentalSums

namespace SyntacticCwF.HoTTComprehension.Judgmental.Universes

open HoTTJudgments (TermEquality TypeEquality TypedSubstitution)
open HoTTJudgments.DependentIdentity (substitute_universe substitute_decode)
open RawBinders (Expr)

variable {Γ Δ X : TelescopeContext}

def universeWritten (Γ : TelescopeContext) : TypeAt Γ :=
  ⟨HoTTRaw.universeType, .universeForm Γ.formed⟩

/-- The Tarski universe is the class of the written universe formation. -/
abbrev universeFamily (Γ : TelescopeContext) : Family Γ := familyClass (universeWritten Γ)

abbrev Code (Γ : TelescopeContext) := Member (universeFamily Γ)

def decodeWritten (code : TermAt (universeWritten Γ)) : TypeAt Γ :=
  ⟨HoTTRaw.decode code.val, .decode code.property⟩

private def codeFrom (raw : WrittenJudgment Γ) (same : familyClass raw.1 = universeFamily Γ) : TermAt (universeWritten Γ) :=
  ⟨raw.2.val, raw.2.property.convert (familyClass_eq_iff.mp same)⟩

private theorem codeFrom_names (raw : WrittenJudgment Γ) (same : familyClass raw.1 = universeFamily Γ) :
    (named (codeFrom raw same)).val = judgmentClass raw :=
  judgmentClass_eq_iff.mpr ⟨(familyClass_eq_iff.mp same).symm, .refl (codeFrom raw same).property⟩

private theorem decoder_respects {first next : WrittenJudgment Γ}
    (same : (judgmentSetoid Γ).r first next) (readFirst : familyClass first.1 = universeFamily Γ) (readNext : familyClass next.1 = universeFamily Γ) :
    familyClass (decodeWritten (codeFrom first readFirst)) = familyClass (decodeWritten (codeFrom next readNext)) :=
  familyClass_eq_iff.mpr (.decodeCongr (same.2.convert (familyClass_eq_iff.mp readFirst)))

private theorem witness_heq {J K : Judgment Γ} (same : J = K)
    {left : familyOf J = universeFamily Γ → Family Γ} {right : familyOf K = universeFamily Γ → Family Γ}
    (pointwise : ∀ first next, left first = right next) : HEq left right := by
  cases same
  exact heq_of_eq (funext fun witness => pointwise witness witness)

/-- Decode only typed universe members. The quotient descent is checked
    by judgmental congruence of decoding on the two code derivations. -/
def decode (code : Code Γ) : Family Γ :=
  (Quotient.hrecOn (motive := fun judgment => familyOf judgment = universeFamily Γ → Family Γ) code.val
    (fun raw same => familyClass (decodeWritten (codeFrom raw same)))
    (fun _ _ same => witness_heq (Quotient.sound (s := judgmentSetoid Γ) same)
      (fun readFirst readNext => decoder_respects same readFirst readNext))) code.property

@[simp] theorem decode_named (code : TermAt (universeWritten Γ)) :
    decode (named code) = familyClass (decodeWritten code) := rfl

/-- Every checked code can be treated through a representative checked
    at the literal universe type. -/
theorem code_induction {motive : Code Γ → Prop} (code : Code Γ)
    (namedCase : ∀ written : TermAt (universeWritten Γ), motive (named written)) : motive code :=
  (Quotient.inductionOn (motive := fun j => ∀ same : familyOf j = universeFamily Γ, motive ⟨j, same⟩) code.val
    fun raw same => by
      have names : named (codeFrom raw same) = (⟨judgmentClass raw, same⟩ : Code Γ) :=
        Subtype.ext (codeFrom_names raw same)
      exact names ▸ namedCase (codeFrom raw same)) code.property

@[simp] theorem pull_universe (f : Arrow Δ Γ) : pullFamily (universeFamily Γ) f = universeFamily Δ :=
  Quotient.inductionOn f fun written =>
    congrArg familyClass (Subtype.ext (substitute_universe written.val))

/-- Substitution of a typed code remains a typed code. -/
def pullCode (f : Arrow Δ Γ) (code : Code Γ) : Code Δ :=
  ⟨pullJudgment code.val f, (familyOf_pull code.val f).trans
    ((congrArg (fun family => pullFamily family f) code.property).trans (pull_universe f))⟩

@[simp] theorem pullCode_identity (code : Code Γ) : pullCode (category.id Γ) code = code :=
  Subtype.ext (pullJudgment_identity code.val)

theorem pullCode_comp (code : Code Γ) (f : Arrow Δ Γ) (g : Arrow X Δ) :
    pullCode g (pullCode f code) = pullCode (comp g f) code :=
  Subtype.ext (pullJudgment_comp code.val f g)

def pullWrittenCode (f : Hom Δ Γ) (code : TermAt (universeWritten Γ)) : TermAt (universeWritten Δ) :=
  ⟨code.val.substitute f.val, by simpa only [universeWritten, substitute_universe] using code.property.substitute f.property⟩

@[simp] theorem pullCode_named (f : Hom Δ Γ) (code : TermAt (universeWritten Γ)) :
    pullCode (classOf f) (named code) = named (pullWrittenCode f code) := by
  apply Subtype.ext
  exact congrArg judgmentClass (writtenJudgment_ext (Subtype.ext (substitute_universe f.val)) rfl)

/-- Decoding commutes strictly with pullback along a judgmental arrow. -/
theorem pull_decode (f : Arrow Δ Γ) (code : Code Γ) :
    pullFamily (decode code) f = decode (pullCode f code) := by
  refine code_induction (motive := fun current => pullFamily (decode current) f = decode (pullCode f current)) code ?_
  intro written
  refine Quotient.inductionOn f ?_
  intro map
  change pullFamily (decode (named written)) (classOf map) = decode (pullCode (classOf map) (named written))
  rw [pullCode_named, decode_named, decode_named]
  exact congrArg familyClass (Subtype.ext (substitute_decode written.val map.val))

section Classifier

private theorem member_value {A B : Family Δ} {left : Member A} {right : Member B}
    (family : A = B) (same : HEq left right) : left.val = right.val := by
  cases family
  exact congrArg Subtype.val (eq_of_heq same)

/-- The universe display represents an arrow together with a code over
    its source, since the universe itself is stable under pullback. -/
noncomputable def readCode (f : Arrow Δ (extension (universeFamily Γ))) : Code Δ :=
  ⟨(readMember (universeFamily Γ) f).val,
    (readMember (universeFamily Γ) f).property.trans (pull_universe (comp f (projection (universeFamily Γ))))⟩

noncomputable def nameCode (f : Arrow Δ Γ) (code : Code Δ) : Arrow Δ (extension (universeFamily Γ)) :=
  nameMember (universeFamily Γ) f ⟨code.val, code.property.trans (pull_universe f).symm⟩

theorem nameCode_project (f : Arrow Δ Γ) (code : Code Δ) :
    comp (nameCode f code) (projection (universeFamily Γ)) = f :=
  nameMember_projection _ _ _

@[simp] theorem readCode_nameCode (f : Arrow Δ Γ) (code : Code Δ) : readCode (nameCode f code) = code := by
  let namedAt : Member (pullFamily (universeFamily Γ) f) := ⟨code.val, code.property.trans (pull_universe f).symm⟩
  have same := member_value (congrArg (pullFamily (universeFamily Γ)) (nameMember_projection _ f namedAt))
    (nameMember_readback _ f namedAt)
  exact Subtype.ext same

@[simp] theorem nameCode_readCode (f : Arrow Δ (extension (universeFamily Γ))) :
    nameCode (comp f (projection (universeFamily Γ))) (readCode f) = f :=
  readMember_pairing (universeFamily Γ) f

theorem readCode_pull (f : Arrow Δ (extension (universeFamily Γ))) (g : Arrow X Δ) :
    readCode (comp g f) = pullCode g (readCode f) := by
  have same := member_value
    ((congrArg (pullFamily (universeFamily Γ)) (category.assoc g f (projection (universeFamily Γ)))).trans
      (pullFamily_comp (universeFamily Γ) (comp f (projection (universeFamily Γ))) g).symm)
    (readMember_pull (universeFamily Γ) f g)
  exact Subtype.ext same

theorem nameCode_pull (f : Arrow Δ Γ) (code : Code Δ) (g : Arrow X Δ) :
    nameCode (comp g f) (pullCode g code) = comp g (nameCode f code) := by
  let incoming := nameCode f code
  have base := (category.assoc g incoming (projection (universeFamily Γ))).trans
    (congrArg (comp g) (nameCode_project f code))
  have value := (readCode_pull incoming g).trans (congrArg (pullCode g) (readCode_nameCode f code))
  have compare := (congrArg (fun map => nameCode map (readCode (comp g incoming))) base).trans
    (congrArg (nameCode (comp g f)) value)
  exact compare.symm.trans (nameCode_readCode (comp g incoming))

noncomputable def genericCode (Γ : TelescopeContext) : Code (extension (universeFamily Γ)) :=
  readCode (category.id (extension (universeFamily Γ)))

/-- The family over the universe context that classifies decodings. -/
noncomputable def universalFamily (Γ : TelescopeContext) : Family (extension (universeFamily Γ)) :=
  decode (genericCode Γ)

theorem pull_genericCode (f : Arrow Δ Γ) (code : Code Δ) : pullCode (nameCode f code) (genericCode Γ) = code := by
  unfold genericCode
  rw [← readCode_pull]
  exact (congrArg readCode (category.then_id (nameCode f code))).trans (readCode_nameCode f code)

theorem pull_universalFamily (f : Arrow Δ Γ) (code : Code Δ) :
    pullFamily (universalFamily Γ) (nameCode f code) = decode code :=
  (pull_decode (nameCode f code) (genericCode Γ)).trans (congrArg decode (pull_genericCode f code))

end Classifier

section WrittenCodes

/-- The written pullback of a decoded declaration extends the
    substitution by its actual lifted tuple. -/
def liftWrittenCode (f : Hom Δ Γ) (code : TermAt (universeWritten Γ)) :
    Hom (extend (decodeWritten (pullWrittenCode f code))) (extend (decodeWritten code)) :=
  ⟨f.val.lift, by
    have lifted := f.property.lift Δ.formed (decodeWritten code).property
    change TypedSubstitution ((extend (decodeWritten code)).written)
      (Δ.written.snoc ((decodeWritten code).val.substitute f.val)) f.val.lift at lifted
    simpa only [extend, decodeWritten, pullWrittenCode, substitute_decode] using lifted⟩

def piCodeWritten (a : TermAt (universeWritten Γ))
    (b : TermAt (universeWritten (extend (decodeWritten a)))) : TermAt (universeWritten Γ) :=
  ⟨HoTTRaw.piCode a.val b.val, .piCode a.property b.property⟩

def sigmaCodeWritten (a : TermAt (universeWritten Γ))
    (b : TermAt (universeWritten (extend (decodeWritten a)))) : TermAt (universeWritten Γ) :=
  ⟨HoTTRaw.sigmaCode a.val b.val, .sigmaCode a.property b.property⟩

theorem pull_piCodeWritten (f : Hom Δ Γ) (a : TermAt (universeWritten Γ))
    (b : TermAt (universeWritten (extend (decodeWritten a)))) :
    pullWrittenCode f (piCodeWritten a b) =
      piCodeWritten (pullWrittenCode f a) (pullWrittenCode (liftWrittenCode f a) b) :=
  Subtype.ext (HoTTRaw.substitute_piCode f.val a.val b.val)

theorem pull_sigmaCodeWritten (f : Hom Δ Γ) (a : TermAt (universeWritten Γ))
    (b : TermAt (universeWritten (extend (decodeWritten a)))) :
    pullWrittenCode f (sigmaCodeWritten a b) =
      sigmaCodeWritten (pullWrittenCode f a) (pullWrittenCode (liftWrittenCode f a) b) :=
  Subtype.ext (HoTTRaw.substitute_sigmaCode f.val a.val b.val)

end WrittenCodes

section DependentCodes

noncomputable def codeRepresentative (code : Code Γ) : TermAt (universeWritten Γ) :=
  memberAt (universeWritten Γ) code.val code.property

@[simp] theorem named_codeRepresentative (code : Code Γ) :
    named (codeRepresentative code) = code :=
  Subtype.ext (memberAt_reads (universeWritten Γ) code.val code.property)

theorem decode_representative (code : Code Γ) :
    familyClass (decodeWritten (codeRepresentative code)) = decode code :=
  (decode_named (codeRepresentative code)).symm.trans (congrArg decode (named_codeRepresentative code))

private theorem domainComparison (code : Code Γ) :
    TypeEquality Γ.written (decodeWritten (codeRepresentative code)).val (familyRepresentative (decode code)).val :=
  familyClass_eq_iff.mp ((decode_representative code).trans (familyClass_representative (decode code)).symm)

private noncomputable def decodeChart (code : Code Γ) :
    Hom (extend (decodeWritten (codeRepresentative code))) (extension (decode code)) :=
  convertExtension (domainComparison code)

/-- A code in the chosen extension is read in the literal decoded
    extension by a checked conversion with identity coordinates. -/
noncomputable def codeBody (a : Code Γ) (b : Code (extension (decode a))) :
    TermAt (universeWritten (extend (decodeWritten (codeRepresentative a)))) :=
  ⟨(codeRepresentative b).val, (decodeChart a).property.convertTerm (codeRepresentative b).property⟩

private theorem codomainComparison (a : Code Γ) (b : Code (extension (decode a))) :
    TypeEquality (extend (decodeWritten (codeRepresentative a))).written
      (decodeWritten (codeBody a b)).val (familyRepresentative (decode b)).val :=
  (convertExtension (domainComparison a)).property.convertTypeEquality
    (familyClass_eq_iff.mp ((decode_representative b).trans (familyClass_representative (decode b)).symm))

noncomputable def piCode (a : Code Γ) (b : Code (extension (decode a))) : Code Γ :=
  named (piCodeWritten (codeRepresentative a) (codeBody a b))

noncomputable def sigmaCode (a : Code Γ) (b : Code (extension (decode a))) : Code Γ :=
  named (sigmaCodeWritten (codeRepresentative a) (codeBody a b))

/-- Decoding the written dependent product code is the chosen
    product family in the same quotient comprehension. -/
theorem decode_piCode (a : Code Γ) (b : Code (extension (decode a))) :
    decode (piCode a b) = Products.form (decode a) (decode b) := by
  unfold piCode
  rw [decode_named]
  exact familyClass_eq_iff.mpr
    ((TypeEquality.decodePi (codeRepresentative a).property (codeBody a b).property).trans
      (.piCongr (domainComparison a) (codomainComparison a b) (familyRepresentative (decode b)).property))

/-- Decoding the written dependent sum code is the chosen
    sum family in the same quotient comprehension. -/
theorem decode_sigmaCode (a : Code Γ) (b : Code (extension (decode a))) :
    decode (sigmaCode a b) = Sums.form (decode a) (decode b) := by
  unfold sigmaCode
  rw [decode_named]
  exact familyClass_eq_iff.mpr
    ((TypeEquality.decodeSigma (codeRepresentative a).property (codeBody a b).property).trans
      (.sigmaCongr (domainComparison a) (codomainComparison a b) (familyRepresentative (decode b)).property))

/-- Lift the quotient substitution through the decoded declaration,
    with its source expressed using the substituted code. -/
noncomputable def liftCode (f : Arrow Δ Γ) (code : Code Γ) :
    Arrow (extension (decode (pullCode f code))) (extension (decode code)) :=
  cast (congrArg (fun A : Family Δ => Arrow (extension A) (extension (decode code))) (pull_decode f code))
    (comprehension.lift (decode code) f)

private noncomputable def moveSource {A B : Family Δ} (same : A = B) (map : Hom (extension A) X) :
    Hom (extension B) X :=
  cast (congrArg (fun T : Family Δ => Hom (extension T) X) same) map

private theorem moveSource_raw {A B : Family Δ} (same : A = B) (map : Hom (extension A) X) :
    (moveSource same map).val = map.val := by
  cases same
  rfl

private theorem moveSource_class {A B : Family Δ} (same : A = B) (map : Hom (extension A) X) :
    classOf (moveSource same map) =
      cast (congrArg (fun T : Family Δ => Arrow (extension T) X) same) (classOf map) := by
  cases same
  rfl

private noncomputable def writtenLiftCode (f : Arrow Δ Γ) (code : Code Γ) :
    Hom (extension (decode (pullCode f code))) (extension (decode code)) :=
  moveSource (pull_decode f code) (Products.reindexing (decode code) f)

private theorem writtenLiftCode_raw (f : Arrow Δ Γ) (code : Code Γ) :
    (writtenLiftCode f code).val = (representative f).val.lift :=
  (moveSource_raw (pull_decode f code) (Products.reindexing (decode code) f)).trans
    (Products.reindexing_raw (decode code) f)

private theorem writtenLiftCode_class (f : Arrow Δ Γ) (code : Code Γ) :
    classOf (writtenLiftCode f code) = liftCode f code := by
  unfold writtenLiftCode liftCode
  rw [moveSource_class, Products.reindexing_class]

private theorem codeBody_names (a : Code Γ) (b : Code (extension (decode a))) :
    named (codeBody a b) = pullCode (classOf (decodeChart a)) b := by
  have written : pullWrittenCode (decodeChart a) (codeRepresentative b) = codeBody a b :=
    Subtype.ext (Expr.substitute_identity (codeRepresentative b).val)
  rw [← written, ← pullCode_named, named_codeRepresentative]

private theorem pull_codeBody (a : Code Γ) (b : Code (extension (decode a)))
    (f : Hom Δ (extend (decodeWritten (codeRepresentative a)))) :
    named (pullWrittenCode f (codeBody a b)) = pullCode (classOf (thenDo f (decodeChart a))) b := by
  rw [← pullCode_named, codeBody_names, pullCode_comp]
  rfl

private theorem reindexed_domain (f : Arrow Δ Γ) (a : Code Γ) :
    TermEquality Δ.written (pullWrittenCode (representative f) (codeRepresentative a)).val
      (codeRepresentative (pullCode f a)).val HoTTRaw.universeType := by
  have namedPull : named (pullWrittenCode (representative f) (codeRepresentative a)) = pullCode f a := by
    rw [← pullCode_named, named_codeRepresentative, classOf_representative]
  have same := namedPull.trans (named_codeRepresentative (pullCode f a)).symm
  exact (judgmentClass_eq_iff.mp (congrArg Subtype.val same)).2

/-- The reindexed body and the selected new body are compared in the
    old reindexed literal decode binder. The binder change has identity
    coordinates, and its typing comes from the equation of domain codes. -/
private theorem reindexed_body (f : Arrow Δ Γ) (a : Code Γ) (b : Code (extension (decode a))) :
    TermEquality (extend (decodeWritten (pullWrittenCode (representative f) (codeRepresentative a)))).written
      (pullWrittenCode (liftWrittenCode (representative f) (codeRepresentative a)) (codeBody a b)).val
      (codeBody (pullCode f a) (pullCode (liftCode f a) b)).val HoTTRaw.universeType := by
  let reindexedCode := pullCode f a
  let reindexedBody := pullCode (liftCode f a) b
  let oldLift := liftWrittenCode (representative f) (codeRepresentative a)
  let newChart : Hom (extend (decodeWritten (pullWrittenCode (representative f) (codeRepresentative a))))
      (extend (decodeWritten (codeRepresentative reindexedCode))) :=
    convertExtension (TypeEquality.decodeCongr (reindexed_domain f a))
  let throughChosen := thenDo newChart (decodeChart reindexedCode)
  let writtenLift := writtenLiftCode f a
  have sameArrow : thenDo oldLift (decodeChart a) = thenDo throughChosen writtenLift := by
    apply Subtype.ext
    funext i
    change (representative f).val.lift i = (writtenLift.val i).substitute Expr.var
    rw [Expr.substitute_identity, writtenLiftCode_raw]
  have old := pull_codeBody a b oldLift
  have new := pull_codeBody reindexedCode reindexedBody newChart
  have newRead : pullCode (classOf throughChosen) reindexedBody =
      pullCode (classOf (thenDo throughChosen writtenLift)) b := by
    change pullCode (classOf throughChosen) (pullCode (liftCode f a) b) = _
    rw [← writtenLiftCode_class f a, pullCode_comp]
    rfl
  have names := old.trans ((congrArg (fun input => pullCode (classOf input) b) sameArrow).trans
    (newRead.symm.trans new.symm))
  have atOld := (judgmentClass_eq_iff.mp (congrArg Subtype.val names)).2
  have rawName : (pullWrittenCode newChart (codeBody reindexedCode reindexedBody)).val =
      (codeBody reindexedCode reindexedBody).val :=
    Expr.substitute_identity (codeBody reindexedCode reindexedBody).val
  exact rawName ▸ atOld

private theorem namedCode_congr {first next : TermAt (universeWritten Δ)}
    (same : TermEquality Δ.written first.val next.val HoTTRaw.universeType) : named first = named next :=
  Subtype.ext (judgmentClass_eq_iff.mpr ⟨.refl (universeWritten Δ).property, same⟩)

/-- Product codes are strictly stable in the code quotient itself. -/
theorem pull_piCode (f : Arrow Δ Γ) (a : Code Γ) (b : Code (extension (decode a))) :
    pullCode f (piCode a b) = piCode (pullCode f a) (pullCode (liftCode f a) b) := by
  let map := representative f
  let oldDomain := codeRepresentative a
  let oldBody := codeBody a b
  calc
    _ = pullCode (classOf map) (piCode a b) :=
      congrArg (fun arrow => pullCode arrow (piCode a b)) (classOf_representative f).symm
    _ = named (pullWrittenCode map (piCodeWritten oldDomain oldBody)) :=
      pullCode_named map (piCodeWritten oldDomain oldBody)
    _ = named (piCodeWritten (pullWrittenCode map oldDomain) (pullWrittenCode (liftWrittenCode map oldDomain) oldBody)) :=
      congrArg named (pull_piCodeWritten map oldDomain oldBody)
    _ = _ := by
      let updatedDomain := codeRepresentative (pullCode f a)
      let updatedBody := codeBody (pullCode f a) (pullCode (liftCode f a) b)
      have same := TermEquality.piCodeCongr (reindexed_domain f a) (reindexed_body f a b) updatedBody.property
      exact namedCode_congr
        (first := piCodeWritten (pullWrittenCode map oldDomain) (pullWrittenCode (liftWrittenCode map oldDomain) oldBody))
        (next := piCodeWritten updatedDomain updatedBody) same

/-- Sum codes satisfy the same strict code-level substitution law. -/
theorem pull_sigmaCode (f : Arrow Δ Γ) (a : Code Γ) (b : Code (extension (decode a))) :
    pullCode f (sigmaCode a b) = sigmaCode (pullCode f a) (pullCode (liftCode f a) b) := by
  let map := representative f
  let oldDomain := codeRepresentative a
  let oldBody := codeBody a b
  calc
    _ = pullCode (classOf map) (sigmaCode a b) :=
      congrArg (fun arrow => pullCode arrow (sigmaCode a b)) (classOf_representative f).symm
    _ = named (pullWrittenCode map (sigmaCodeWritten oldDomain oldBody)) :=
      pullCode_named map (sigmaCodeWritten oldDomain oldBody)
    _ = named (sigmaCodeWritten (pullWrittenCode map oldDomain) (pullWrittenCode (liftWrittenCode map oldDomain) oldBody)) :=
      congrArg named (pull_sigmaCodeWritten map oldDomain oldBody)
    _ = _ := by
      let updatedDomain := codeRepresentative (pullCode f a)
      let updatedBody := codeBody (pullCode f a) (pullCode (liftCode f a) b)
      have same := TermEquality.sigmaCodeCongr (reindexed_domain f a) (reindexed_body f a b) updatedBody.property
      exact namedCode_congr
        (first := sigmaCodeWritten (pullWrittenCode map oldDomain) (pullWrittenCode (liftWrittenCode map oldDomain) oldBody))
        (next := sigmaCodeWritten updatedDomain updatedBody) same

/-- The decoded families satisfy the induced strict reindexing laws. -/
theorem pull_decoded_piCode (f : Arrow Δ Γ) (a : Code Γ) (b : Code (extension (decode a))) :
    pullFamily (decode (piCode a b)) f = decode (piCode (pullCode f a) (pullCode (liftCode f a) b)) :=
  (pull_decode f (piCode a b)).trans (congrArg decode (pull_piCode f a b))

theorem pull_decoded_sigmaCode (f : Arrow Δ Γ) (a : Code Γ) (b : Code (extension (decode a))) :
    pullFamily (decode (sigmaCode a b)) f = decode (sigmaCode (pullCode f a) (pullCode (liftCode f a) b)) :=
  (pull_decode f (sigmaCode a b)).trans (congrArg decode (pull_sigmaCode f a b))

end DependentCodes
end SyntacticCwF.HoTTComprehension.Judgmental.Universes
