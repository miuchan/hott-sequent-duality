import SyntacticCwFHoTTSequentStructuralEliminatorInverse

namespace SyntacticCwF.HoTTSequent

open HoTTJudgments
open HoTTRaw (Ty Term Sub signature)
open RawBinders (Expr Substitution)

variable {n m : Nat} {Γ : Context n} {Δ : Context m}

/-- Literal relabelling of the indices commutes with reverse reading. -/
theorem Proof.toTermDerivation_relabels {a b : Term n} {A B : Ty n}
    (tree : Proof Γ a A) (term : a = b) (type : A = B) :
    (tree.relabel term type).toTermDerivation = tree.toTermDerivation.relabel term type := by
  cases term
  cases type
  rfl

theorem Proof.toTermDerivation_relabelContext {a : Term n} {A : Ty n} {E : Context n}
    (tree : Proof Γ a A) (same : Γ = E) :
    (tree.relabelContext same).toTermDerivation = tree.toTermDerivation.relabelContext same := by
  cases same
  rfl

theorem SubstitutionProof.toTermTuple_relabel {f g : Sub n m}
    (tree : SubstitutionProof Γ Δ f) (same : f = g) :
    (tree.relabel same).toTermTuple = tree.toTermTuple.relabel same := by
  cases same
  rfl

theorem SubstitutionProof.toTermTuple_relabelTarget {f : Sub n m} {E : Context m}
    (tree : SubstitutionProof Γ Δ f) (same : Δ = E) :
    (tree.relabelTarget same).toTermTuple = tree.toTermTuple.relabelTarget same := by
  cases same
  rfl

/-- The section of a sequent's actual term reads as the term-side
    section of that same term, with identical dependent indices. -/
theorem SubstitutionProof.toTermTuple_termSection {A : Ty n} {a : Term n}
    (base : WellFormed Γ) (type : Formed Γ A) (value : Proof Γ a A) :
    (SubstitutionProof.termSection base type value).toTermTuple =
      TermTuple.termSection base type value.toTermDerivation := by
  unfold SubstitutionProof.termSection TermTuple.termSection
  change TermTuple.pair type (TermTuple.identity base)
      ((value.relabel rfl (Expr.substitute_identity A).symm).toTermDerivation) = _
  rw [Proof.toTermDerivation_relabels]

/-- The written lift keeps the reverse-read earlier tuple and its
    actual freshly bound variable. -/
theorem SubstitutionProof.toTermTuple_lift {f : Sub n m} {A : Ty n}
    (tree : SubstitutionProof Γ Δ f) (target : WellFormed Δ) (type : Formed Γ A) :
    (tree.lift target type).toTermTuple = tree.toTermTuple.lift target type := by
  unfold SubstitutionProof.lift TermTuple.lift
  rw [SubstitutionProof.toTermTuple_relabel]
  congr 1
  simp only [SubstitutionProof.toTermTuple]
  exact congrArg (TermTuple.pair type _) (Proof.toTermDerivation_relabels _ rfl _)

/-- Both structural expansions read to the same intrinsic term
    substitution, including the actual term section. -/
theorem StructuralExpansion.reads_equal {a : Term n} {A : Ty n} {first next : Proof Γ a A}
    (expansion : StructuralExpansion first next) :
    first.toTermDerivation = next.toTermDerivation := by
  cases expansion with
  | cut base type head value =>
    change head.toTermDerivation.substitute (TermTuple.termSection base type value.toTermDerivation) =
      head.toTermDerivation.substitute (SubstitutionProof.termSection base type value).toTermTuple
    rw [SubstitutionProof.toTermTuple_termSection]
  | continuation base type head body =>
    change body.toTermDerivation.substitute (TermTuple.termSection base type head.toTermDerivation) =
      body.toTermDerivation.substitute (SubstitutionProof.termSection base type head).toTermTuple
    rw [SubstitutionProof.toTermTuple_termSection]

theorem StructuralExpansion.reverse {a : Term n} {A : Ty n} {first next : Proof Γ a A}
    (expansion : StructuralExpansion first next) : TermStructuralEq first.toTermDerivation next.toTermDerivation :=
  expansion.reads_equal ▸ .refl first.toTermDerivation

theorem readPiHead_congr {A : Ty n} {B : Ty (n+1)} {a : Term n} {first next : TermDerivation Γ a A}
    (base : WellFormed Γ) (domain : Formed Γ A) (codomain : Formed (Γ.snoc A) B) (same : TermStructuralEq first next) :
    TermStructuralEq (TermDerivation.readPiHead base domain codomain first) (TermDerivation.readPiHead base domain codomain next) := by
  unfold TermDerivation.readPiHead
  apply TermStructuralEq.relabel
  exact .apply _ _ (.refl _) (.substitute same (.refl _))

theorem readSigmaHead_congr {A : Ty n} {B C : Ty (n+1)} {branch : Term (n+2)}
    {first next : TermDerivation ((Γ.snoc A).snoc B) branch (C.substitute (sumBranchMap A B))}
    (base : WellFormed Γ) (domain : Formed Γ A) (codomain : Formed (Γ.snoc A) B)
    (motive : Formed (Γ.snoc (HoTTRaw.sigma A B)) C) (same : TermStructuralEq first next) :
    TermStructuralEq (TermDerivation.readSigmaHead base domain codomain motive first)
      (TermDerivation.readSigmaHead base domain codomain motive next) := by
  unfold TermDerivation.readSigmaHead
  apply TermStructuralEq.relabel
  exact .sigmaElim _ _ _ ((same.substitute (.refl _)).relabel _ _) (.refl _)

theorem readJHead_congr {A : Ty n} {C : Ty (n+3)} {branch : Term (n+1)} {a b : Term n}
    {first next : TermDerivation (Γ.snoc A) branch (C.substitute (HoTTRaw.identityDiagonal A))}
    {left leftAfter : TermDerivation Γ a A} {right rightAfter : TermDerivation Γ b A}
    (base : WellFormed Γ) (type : Formed Γ A) (motive : Formed (identityContext Γ A) C)
    (method : TermStructuralEq first next) (leftEq : TermStructuralEq left leftAfter) (rightEq : TermStructuralEq right rightAfter) :
    TermStructuralEq (TermDerivation.readJHead base type motive first left right)
      (TermDerivation.readJHead base type motive next leftAfter rightAfter) := by
  unfold TermDerivation.readJHead
  apply TermStructuralEq.relabel
  exact .j _ _ ((method.substitute (.refl _)).relabel _ _) (leftEq.substitute (.refl _))
    (rightEq.substitute (.refl _)) (.refl _)

theorem lastProof_reads {A : Ty n} (base : WellFormed Γ) (type : Formed Γ A) :
    (lastProof base type).toTermDerivation = principalVariable base type :=
  Proof.toTermDerivation_relabels _ rfl _

theorem liftedProjection_reads {A : Ty n} (base : WellFormed Γ) (type : Formed Γ A) :
    (liftedProjection base type).toTermTuple = liftedProjectionTuple base type :=
  SubstitutionProof.toTermTuple_lift _ _ _

theorem lastSection_reads {A : Ty n} (base : WellFormed Γ) (type : Formed Γ A) :
    (lastSection base type).toTermTuple = lastSectionTuple base type := by
  unfold lastSection lastSectionTuple
  rw [SubstitutionProof.toTermTuple_termSection, lastProof_reads]

/-- Only the local exchanges of an eliminator head against its
    principal lifted substitution are needed beyond the common
    structural term-side laws. -/
structure HeadExchangeReads where
  pi : ∀ {n m : Nat} {Γ : Context n} {Δ : Context m} {A : Ty n} {B : Ty (n+1)} {a : Term n} {f : Sub n m}
      (base : WellFormed Γ) (target : WellFormed Δ) (domain : Formed Γ A) (codomain : Formed (Γ.snoc A) B)
      (argument : Proof Γ a A) (map : SubstitutionProof Γ Δ f),
    TermStructuralEq
      ((((Proof.piHead base domain codomain argument).substitute (map.lift target (.pi domain codomain))).relabel
          (HoTTSequent.piHead_exchange f A B a) (piHead_result_exchange f B a)).relabelContext
            (congrArg (Context.snoc Δ) (piPrincipal_substitute f A B))).toTermDerivation
      (Proof.reindexPiHead target domain codomain argument map).toTermDerivation
  sigma : ∀ {n m : Nat} {Γ : Context n} {Δ : Context m} {A : Ty n} {B C : Ty (n+1)} {branch : Term (n+2)} {f : Sub n m}
      (base : WellFormed Γ) (target : WellFormed Δ) (domain : Formed Γ A) (codomain : Formed (Γ.snoc A) B)
      (motive : Formed (Γ.snoc (HoTTRaw.sigma A B)) C)
      (method : Proof ((Γ.snoc A).snoc B) branch (C.substitute (sumBranchMap A B))) (map : SubstitutionProof Γ Δ f),
    TermStructuralEq
      ((((Proof.sigmaHead base domain codomain motive method).substitute (map.lift target (.sigma domain codomain))).relabel
          (HoTTSequent.sigmaHead_exchange f A B C branch) rfl).relabelContext
            (congrArg (Context.snoc Δ) (sigmaPrincipal_substitute f A B))).toTermDerivation
      (Proof.reindexSigmaHead target domain codomain motive method map).toTermDerivation
  j : ∀ {n m : Nat} {Γ : Context n} {Δ : Context m} {A : Ty n} {C : Ty (n+3)} {branch : Term (n+1)} {a b : Term n} {f : Sub n m}
      (base : WellFormed Γ) (target : WellFormed Δ) (type : Formed Γ A) (motive : Formed (identityContext Γ A) C)
      (method : Proof (Γ.snoc A) branch (C.substitute (HoTTRaw.identityDiagonal A)))
      (first : Proof Γ a A) (next : Proof Γ b A) (map : SubstitutionProof Γ Δ f),
    TermStructuralEq
      ((((Proof.jHead base type motive method first next).substitute
          (map.lift target (.identity type first.read next.read))).relabel
          (HoTTSequent.jHead_exchange f A C branch a b) (jHead_result_exchange f C a b)).relabelContext
            (congrArg (Context.snoc Δ) (substitute_identityType A a b f))).toTermDerivation
      (Proof.reindexJHead base target type motive method first next map).toTermDerivation
private theorem Proof.read_substituteCode {a : Term n} {f : Sub n m}
    (code : Proof Γ a HoTTRaw.universeType) (map : SubstitutionProof Γ Δ f) :
    (code.substituteCode map).toTermDerivation = code.toTermDerivation.substituteCode map.toTermTuple :=
  Proof.toTermDerivation_relabels (code.substitute map) rfl (DependentIdentity.substitute_universe f)

private theorem Proof.read_substituteCodeBody {a : Term n} {b : Term (n+1)} {f : Sub n m}
    (domain : HasTerm Γ a HoTTRaw.universeType)
    (body : Proof (Γ.snoc (HoTTRaw.decode a)) b HoTTRaw.universeType)
    (target : WellFormed Δ) (map : SubstitutionProof Γ Δ f) :
    (body.substituteCodeBody domain target map).toTermDerivation =
      body.toTermDerivation.substituteCodeBody domain target map.toTermTuple := by
  unfold Proof.substituteCodeBody TermDerivation.substituteCodeBody
  rw [Proof.toTermDerivation_relabelContext, Proof.read_substituteCode, SubstitutionProof.toTermTuple_lift]

private theorem Proof.read_substituteDecoded {a b : Term n} {f : Sub n m}
    (tree : Proof Γ b (HoTTRaw.decode a)) (map : SubstitutionProof Γ Δ f) :
    (tree.substituteDecoded map).toTermDerivation = tree.toTermDerivation.substituteDecoded map.toTermTuple :=
  Proof.toTermDerivation_relabels (tree.substitute map) rfl (DependentIdentity.substitute_decode a f)

private theorem variable_pair_last_reads {A : Ty n} {a : Term m} {f : Sub n m}
    (base : WellFormed Γ) (type : Formed Γ A) (map : SubstitutionProof Γ Δ f) (value : Proof Δ a (A.substitute f)) :
    TermStructuralEq (((Proof.var 0 (.snoc base type)).substitute (.pair type map value)).relabel rfl
      (weaken_snoc A f a)).toTermDerivation value.toTermDerivation := by
  have moved := Proof.toTermDerivation_relabels ((Proof.var 0 (.snoc base type)).substitute (.pair type map value))
    rfl (weaken_snoc A f a)
  exact moved.symm ▸ TermStructuralEq.variable_pair_last base type map.toTermTuple value.toTermDerivation

private theorem variable_pair_earlier_reads {A : Ty n} {a : Term m} {f : Sub n m}
    (base : WellFormed Γ) (type : Formed Γ A) (map : SubstitutionProof Γ Δ f) (value : Proof Δ a (A.substitute f))
    (i : Fin n) :
    TermStructuralEq (((Proof.var i.succ (.snoc base type)).substitute (.pair type map value)).relabel rfl
      (weaken_snoc (Γ.lookup i) f a)).toTermDerivation ((Proof.var i base).substitute map).toTermDerivation := by
  have moved := Proof.toTermDerivation_relabels ((Proof.var i.succ (.snoc base type)).substitute (.pair type map value))
    rfl (weaken_snoc (Γ.lookup i) f a)
  exact moved.symm ▸ TermStructuralEq.variable_pair_earlier base type map.toTermTuple value.toTermDerivation i

local macro "complete_reverse_cases" reads:ident : tactic =>
  `(tactic| first
    | case refl => exact .refl _
      case symm _ ih => exact ih.symm
      case trans _ _ left right => exact left.trans right
      case expand expansion => exact expansion.reverse
      case identity base proof =>
        rw [Proof.toTermDerivation_relabels]
        exact .identity base proof.toTermDerivation
      case fusion proof first next =>
        rw [Proof.toTermDerivation_relabels]
        exact .fusion proof.toTermDerivation first.toTermTuple next.toTermTuple
      case newest_section base type term =>
        rw [Proof.toTermDerivation_relabels]
        change TermStructuralEq
          (((lastProof base type).toTermDerivation.substitute (SubstitutionProof.termSection base type term).toTermTuple).relabel rfl _)
          term.toTermDerivation
        rw [lastProof_reads, SubstitutionProof.toTermTuple_termSection]
        exact .newest_section base type term.toTermDerivation
      case newest_lift base target type tuple =>
        rw [Proof.toTermDerivation_relabels]
        change TermStructuralEq
          (((lastProof base type).toTermDerivation.substitute (tuple.lift target type).toTermTuple).relabel rfl _)
          (lastProof target (type.substitute tuple.read)).toTermDerivation
        rw [lastProof_reads, lastProof_reads, SubstitutionProof.toTermTuple_lift]
        exact .newest_lift base target type tuple.toTermTuple
      case ua_substitute source target declaration map =>
        rw [Proof.toTermDerivation_relabels]
        exact .ua_substitute source target declaration map.toTermTuple
      case lambda_substitute domain codomain method target map =>
        simp only [Proof.toTermDerivation_relabels, Proof.toTermDerivation, SubstitutionProof.toTermTuple_lift]
        exact .lambda_substitute domain codomain method.toTermDerivation target map.toTermTuple
      case pair_substitute domain codomain first next target map =>
        simp only [Proof.toTermDerivation_relabels, Proof.toTermDerivation]
        exact .pair_substitute domain codomain first.toTermDerivation next.toTermDerivation target map.toTermTuple
      case refl_substitute type value map =>
        rw [Proof.toTermDerivation_relabels]
        exact .refl_substitute type value.toTermDerivation map.toTermTuple
      case convert_substitute value equation map =>
        exact .convert_substitute value.toTermDerivation equation map.toTermTuple
      case piCode_substitute domain body target map =>
        simp only [Proof.toTermDerivation_relabels, Proof.toTermDerivation, Proof.read_substituteCode]
        have moved := Proof.read_substituteCodeBody domain.read body target map
        exact moved.symm ▸ TermStructuralEq.piCode_substitute domain.toTermDerivation body.toTermDerivation target map.toTermTuple
      case sigmaCode_substitute domain body target map =>
        simp only [Proof.toTermDerivation_relabels, Proof.toTermDerivation, Proof.read_substituteCode]
        have moved := Proof.read_substituteCodeBody domain.read body target map
        exact moved.symm ▸ TermStructuralEq.sigmaCode_substitute domain.toTermDerivation body.toTermDerivation target map.toTermTuple
      case identityCode_substitute code first next map =>
        simp only [Proof.toTermDerivation_relabels, Proof.toTermDerivation, Proof.read_substituteCode,
          Proof.read_substituteDecoded]
        exact .identityCode_substitute code.toTermDerivation first.toTermDerivation next.toTermDerivation map.toTermTuple
      case variable_project base type i =>
        rw [Proof.toTermDerivation_relabels]
        exact .variable_project base type i
      case variable_pair_last base type map value => exact variable_pair_last_reads base type map value
      case variable_pair_earlier base type map value i => exact variable_pair_earlier_reads base type map value i
      case lambda domain codomain _ ih => exact .lambda domain codomain ih
      case pair domain codomain _ _ left right => exact .pair domain codomain left right
      case reflTerm _ _ _ _ ih => exact .reflTerm _ ih
      case piCode _ _ first next => exact .piCode first next
      case sigmaCode _ _ first next => exact .sigmaCode first next
      case identityCode _ _ _ code left right => exact .identityCode code left right
      case piHead base domain codomain _ ih => exact readPiHead_congr base domain codomain ih
      case sigmaHead base domain codomain motive _ ih => exact readSigmaHead_congr base domain codomain motive ih
      case jHead base domain motive _ _ _ method left right => exact readJHead_congr base domain motive method left right
      case piHead_exchange base target domain codomain argument map => exact ($reads).pi base target domain codomain argument map
      case sigmaHead_exchange base target domain codomain motive method map => exact ($reads).sigma base target domain codomain motive method map
      case jHead_exchange base target type motive method first next map => exact ($reads).j base target type motive method first next map
      case substitute _ _ same tuples => exact .substitute same tuples
      case convert conversion _ ih => exact .convert conversion ih
      case cut base type _ _ head value =>
        exact .substitute head (.pair type (.refl _) (value.relabel rfl _))
      case continuation base type _ _ head body =>
        exact .substitute body (.pair type (.refl _) (head.relabel rfl _))
      case refl => intro _; exact .refl _
      case symm => intro ih; exact ih.symm
      case trans _ _ _ left => intro right; exact left.trans right
      case compose _ _ first next => exact .compose first next
      case pair _ type _ _ _ _ _ _ left right => exact .pair _ left right
      case projection_section base type term =>
        rw [SubstitutionProof.toTermTuple_relabel]
        change TermTupleEq
          (((TermTuple.project type).compose (SubstitutionProof.termSection base type term).toTermTuple).relabel _)
          (.identity base)
        rw [SubstitutionProof.toTermTuple_termSection]
        exact .projection_section base type term.toTermDerivation
      case lift_congr target type _ ih =>
        rw [SubstitutionProof.toTermTuple_lift, SubstitutionProof.toTermTuple_lift]
        exact .lift_congr target type ih
      case lift_identity base type =>
        rw [SubstitutionProof.toTermTuple_relabel, SubstitutionProof.toTermTuple_relabelTarget, SubstitutionProof.toTermTuple_lift]
        exact .lift_identity base type
      case lift_compose first next middle target type =>
        rw [SubstitutionProof.toTermTuple_relabel, SubstitutionProof.toTermTuple_relabelTarget]
        simp only [SubstitutionProof.toTermTuple, SubstitutionProof.toTermTuple_lift]
        exact .lift_compose first.toTermTuple next.toTermTuple middle target type
      case projection_lift tuple target type =>
        rw [SubstitutionProof.toTermTuple_relabel]
        simp only [SubstitutionProof.toTermTuple, SubstitutionProof.toTermTuple_lift]
        exact .projection_lift tuple.toTermTuple target type
      case section_exchange base target type head map =>
        rw [SubstitutionProof.toTermTuple_relabel]
        simp only [SubstitutionProof.toTermTuple, SubstitutionProof.toTermTuple_lift,
          SubstitutionProof.toTermTuple_termSection, Proof.toTermDerivation]
        exact .section_exchange base target type head.toTermDerivation map.toTermTuple
      case liftedProjection_section base type =>
        rw [SubstitutionProof.toTermTuple_relabel]
        simp only [SubstitutionProof.toTermTuple, liftedProjection_reads, lastSection_reads]
        exact .liftedProjection_section base type)

/-- Reverse reading is compatible with structural congruence at every
    depth, given the three exact top-level principal head exchanges. -/
theorem StructuralProofEq.reverseCongruence (reads : HeadExchangeReads)
    {n : Nat} {Γ : Context n} {a : Term n} {A : Ty n} {first next : Proof Γ a A}
    (same : StructuralProofEq first next) : TermStructuralEq first.toTermDerivation next.toTermDerivation := by
  induction same using StructuralProofEq.rec
    (motive_2 := fun f g _ => TermTupleEq f.toTermTuple g.toTermTuple)
  complete_reverse_cases reads

theorem StructuralTupleEq.reverseCongruence (reads : HeadExchangeReads)
    {n m : Nat} {Γ : Context n} {Δ : Context m} {f : Sub n m} {first next : SubstitutionProof Γ Δ f}
    (same : StructuralTupleEq first next) : TermTupleEq first.toTermTuple next.toTermTuple := by
  induction same using StructuralTupleEq.rec
    (motive_1 := fun f g _ => TermStructuralEq f.toTermDerivation g.toTermDerivation)
  complete_reverse_cases reads

end SyntacticCwF.HoTTSequent
