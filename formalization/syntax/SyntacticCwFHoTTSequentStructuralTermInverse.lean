import SyntacticCwFHoTTSequentStructuralRoundtrip
import SyntacticCwFHoTTSequentStructuralEliminatorSubstitution

namespace SyntacticCwF.HoTTSequent

open HoTTJudgments
open HoTTRaw (Ty Term Sub signature)
open RawBinders (Arguments Expr Substitution)

section TermSubstitution

variable {n m : Nat} {Γ : Context n} {Δ : Context m}

theorem productApplication_substitute (A : Ty n) (B : Ty (n+1)) (f a : Term n) (map : Sub n m) :
    (HoTTRaw.apply A B f a).substitute map =
      HoTTRaw.apply (A.substitute map) (B.substitute map.lift) (f.substitute map) (a.substitute map) :=
  Arguments.substitute_node (S := signature) .apply (.cons A (.cons B (.cons f (.cons a .nil)))) map

theorem TermDerivation.relabel_trans {a b c : Term n} {A B C : Ty n}
    (first : a = b) (next : b = c) (firstType : A = B) (nextType : B = C) (tree : TermDerivation Γ a A) :
    (tree.relabel first firstType).relabel next nextType = tree.relabel (first.trans next) (firstType.trans nextType) := by
  cases first
  cases next
  cases firstType
  cases nextType
  rfl

theorem TermDerivation.substitute_relabel {a b : Term n} {A B : Ty n} {map : Sub n m}
    (first : a = b) (type : A = B) (tree : TermDerivation Γ a A) (tuple : TermTuple Γ Δ map) :
    (tree.relabel first type).substitute tuple =
      (tree.substitute tuple).relabel (congrArg (fun a => a.substitute map) first) (congrArg (fun A => A.substitute map) type) := by
  cases first
  cases type
  rfl

theorem TermDerivation.substitute_relabel_map {a : Term n} {A : Ty n} {map next : Sub n m}
    (tree : TermDerivation Γ a A) (tuple : TermTuple Γ Δ map) (same : map = next) :
    (tree.substitute tuple).relabel (congrArg (fun sub => a.substitute sub) same) (congrArg (fun sub => A.substitute sub) same) =
    tree.substitute (tuple.relabel same) := by
  cases same
  rfl

/-- Relabel a lexical application through exact equalities of its
    annotations and its two written operands. -/
theorem TermDerivation.apply_relabel {A D : Ty n} {B E : Ty (n+1)} {f g a b : Term n}
    (domain : Formed Γ A) (codomain : Formed (Γ.snoc A) B) (nextDomain : Formed Γ D) (nextCodomain : Formed (Γ.snoc D) E)
    (fn : TermDerivation Γ f (HoTTRaw.pi A B)) (argument : TermDerivation Γ a A)
    (sameDomain : A = D) (sameCodomain : B = E) (functions : f = g) (arguments : a = b)
    (readTerm : HoTTRaw.apply A B f a = HoTTRaw.apply D E g b)
    (readType : B.substitute (Substitution.termSection a) = E.substitute (Substitution.termSection b)) :
    (TermDerivation.apply domain codomain fn argument).relabel readTerm readType =
      TermDerivation.apply nextDomain nextCodomain
        (fn.relabel functions ((congrArg (fun A => HoTTRaw.pi A B) sameDomain).trans (congrArg (HoTTRaw.pi D) sameCodomain)))
        (argument.relabel arguments sameDomain) := by
  cases sameDomain
  cases sameCodomain
  cases functions
  cases arguments
  rfl


/-- Transport an intrinsic tuple along a literal equality of target contexts. -/
def TermTuple.relabelTarget {X : Context m} {map : Sub n m} (tuple : TermTuple Γ Δ map)
    (same : Δ = X) : TermTuple Γ X map := by
  cases same
  exact tuple

/-- Transport an intrinsic term along a literal equality of contexts. -/
def TermDerivation.relabelContext {X : Context n} {a : Term n} {A : Ty n} (tree : TermDerivation Γ a A)
    (same : Γ = X) : TermDerivation X a A := by
  cases same
  exact tree


section CodeSubstitution

variable {f : Sub n m}

/-- Substitute a code at the literal universe type. -/
def TermDerivation.substituteCode {a : Term n} (code : TermDerivation Γ a HoTTRaw.universeType) (map : TermTuple Γ Δ f) :
    TermDerivation Δ (a.substitute f) HoTTRaw.universeType :=
  (code.substitute map).relabel rfl (DependentIdentity.substitute_universe f)

/-- Substitute the dependent code body along the actual lifted tuple,
    using the literal read of the reindexed decoded declaration. -/
def TermDerivation.substituteCodeBody {a : Term n} {b : Term (n+1)}
    (domain : HasTerm Γ a HoTTRaw.universeType)
    (body : TermDerivation (Γ.snoc (HoTTRaw.decode a)) b HoTTRaw.universeType)
    (target : WellFormed Δ) (map : TermTuple Γ Δ f) :
    TermDerivation (Δ.snoc (HoTTRaw.decode (a.substitute f))) (b.substitute f.lift) HoTTRaw.universeType :=
  (body.substituteCode (map.lift target (.decode domain))).relabelContext
    (congrArg (Context.snoc Δ) (DependentIdentity.substitute_decode a f))

/-- Substitute a member of a decoded type at the substituted code. -/
def TermDerivation.substituteDecoded {a b : Term n} (tree : TermDerivation Γ b (HoTTRaw.decode a)) (map : TermTuple Γ Δ f) :
    TermDerivation Δ (b.substitute f) (HoTTRaw.decode (a.substitute f)) :=
  (tree.substitute map).relabel rfl (DependentIdentity.substitute_decode a f)

end CodeSubstitution

/-- The actual term tuple that lifts the projection over the same declaration. -/
def liftedProjectionTuple {A : Ty n} (base : WellFormed Γ) (type : Formed Γ A) :
    TermTuple (Γ.snoc A) ((Γ.snoc A).snoc (A.substitute (projection n))) (projection n).lift :=
  (TermTuple.project type).lift (.snoc base type) type

/-- The actual term tuple that supplies the newest variable after the lifted projection. -/
def lastSectionTuple {A : Ty n} (base : WellFormed Γ) (type : Formed Γ A) :
    TermTuple ((Γ.snoc A).snoc (A.substitute (projection n))) (Γ.snoc A) (Substitution.termSection (newest n)) :=
  TermTuple.termSection (.snoc base type) (type.substitute (.project type)) (principalVariable base type)

end TermSubstitution

mutual

/-- Structural congruence for the intrinsic term-side trees. Its equations
    act on the written term and substitution constructors themselves. -/
inductive TermStructuralEq : {n : Nat} → {Γ : Context n} → {a : Term n} → {A : Ty n} →
    TermDerivation Γ a A → TermDerivation Γ a A → Prop where
  | refl (term : TermDerivation Γ a A) : TermStructuralEq term term
  | symm {first next : TermDerivation Γ a A} : TermStructuralEq first next → TermStructuralEq next first
  | trans {first middle next : TermDerivation Γ a A} :
      TermStructuralEq first middle → TermStructuralEq middle next → TermStructuralEq first next
  | identity {Γ : Context n} {a : Term n} {A : Ty n} (base : WellFormed Γ) (term : TermDerivation Γ a A) :
      TermStructuralEq ((term.substitute (.identity base)).relabel a.substitute_identity A.substitute_identity) term
  | fusion {Γ : Context n} {Δ : Context m} {X : Context k} {A : Ty n} {a : Term n} {f : Sub n m} {g : Sub m k}
      (term : TermDerivation Γ a A) (first : TermTuple Γ Δ f) (next : TermTuple Δ X g) :
      TermStructuralEq
        (((term.substitute first).substitute next).relabel (Expr.substitute_comp f g a) (Expr.substitute_comp f g A))
        (term.substitute (.compose first next))
  | substitute {Γ : Context n} {Δ : Context m} {a : Term n} {A : Ty n} {f : Sub n m}
      {first next : TermDerivation Γ a A} {map mapAfter : TermTuple Γ Δ f} :
      TermStructuralEq first next → TermTupleEq map mapAfter →
      TermStructuralEq (first.substitute map) (next.substitute mapAfter)
  | newest_section {Γ : Context n} {A : Ty n} {a : Term n} (base : WellFormed Γ) (type : Formed Γ A)
      (term : TermDerivation Γ a A) :
      TermStructuralEq
        (((principalVariable base type).substitute (TermTuple.termSection base type term)).relabel rfl (cancel_projection A a))
        term
  | newest_lift {Γ : Context n} {Δ : Context m} {A : Ty n} {f : Sub n m}
      (base : WellFormed Γ) (target : WellFormed Δ) (type : Formed Γ A) (tuple : TermTuple Γ Δ f) :
      TermStructuralEq
        (((principalVariable base type).substitute (tuple.lift target type)).relabel rfl (reindex_projection A f))
        (principalVariable target (type.substitute tuple.typed))
  | ua_substitute {Γ : Context n} {Δ : Context m} {f : Sub n m}
      (source : WellFormed Γ) (target : WellFormed Δ) (declaration : Formed Context.empty HoTTUnivalence.uaType)
      (map : TermTuple Γ Δ f) :
      TermStructuralEq
        (((TermDerivation.ua source declaration).substitute map).relabel (HoTTRaw.substitute_ua f) (HoTTUnivalence.uaTypeAt_substitute f))
        (.ua target declaration)
  | lambda_substitute {Γ : Context n} {Δ : Context m} {A : Ty n} {B : Ty (n+1)} {body : Term (n+1)} {f : Sub n m}
      (domain : Formed Γ A) (codomain : Formed (Γ.snoc A) B)
      (method : TermDerivation (Γ.snoc A) body B) (target : WellFormed Δ) (map : TermTuple Γ Δ f) :
      TermStructuralEq
        (((TermDerivation.lambda domain codomain method).substitute map).relabel
          (DependentIdentity.substitute_lambda A B body f) (piPrincipal_substitute f A B))
        (.lambda (domain.substitute map.typed) (codomain.substitute (map.lift target domain).typed)
          (method.substitute (map.lift target domain)))
  | pair_substitute {Γ : Context n} {Δ : Context m} {A : Ty n} {B : Ty (n+1)} {a b : Term n} {f : Sub n m}
      (domain : Formed Γ A) (codomain : Formed (Γ.snoc A) B)
      (first : TermDerivation Γ a A) (next : TermDerivation Γ b (B.substitute (Substitution.termSection a)))
      (target : WellFormed Δ) (map : TermTuple Γ Δ f) :
      TermStructuralEq (((TermDerivation.pair domain codomain first next).substitute map).relabel
          (pairTerm_substitute A B a b f) (sigmaPrincipal_substitute f A B))
        (.pair (domain.substitute map.typed) (codomain.substitute (map.lift target domain).typed)
          (first.substitute map) ((next.substitute map).relabel rfl (productResult_substitute B a f)))
  | refl_substitute {Γ : Context n} {Δ : Context m} {A : Ty n} {a : Term n} {f : Sub n m}
      (type : Formed Γ A) (value : TermDerivation Γ a A) (map : TermTuple Γ Δ f) :
      TermStructuralEq (((TermDerivation.refl type value).substitute map).relabel
          (HoTTRaw.substitute_refl f A a) (substitute_identityType A a a f))
        (.refl (type.substitute map.typed) (value.substitute map))
  | convert_substitute {Γ : Context n} {Δ : Context m} {A B : Ty n} {a : Term n} {f : Sub n m}
      (value : TermDerivation Γ a A) (equation : TypeEquality Γ A B) (map : TermTuple Γ Δ f) :
      TermStructuralEq ((TermDerivation.convert value equation).substitute map)
        (.convert (value.substitute map) (equation.substitute map.typed))
  | piCode_substitute {Γ : Context n} {Δ : Context m} {a : Term n} {b : Term (n+1)} {f : Sub n m}
      (domain : TermDerivation Γ a HoTTRaw.universeType) (body : TermDerivation (Γ.snoc (HoTTRaw.decode a)) b HoTTRaw.universeType)
      (target : WellFormed Δ) (map : TermTuple Γ Δ f) :
      TermStructuralEq (((TermDerivation.piCode domain body).substitute map).relabel
          (HoTTRaw.substitute_piCode f a b) (DependentIdentity.substitute_universe f))
        (.piCode (domain.substituteCode map) (body.substituteCodeBody domain.typed target map))
  | sigmaCode_substitute {Γ : Context n} {Δ : Context m} {a : Term n} {b : Term (n+1)} {f : Sub n m}
      (domain : TermDerivation Γ a HoTTRaw.universeType) (body : TermDerivation (Γ.snoc (HoTTRaw.decode a)) b HoTTRaw.universeType)
      (target : WellFormed Δ) (map : TermTuple Γ Δ f) :
      TermStructuralEq (((TermDerivation.sigmaCode domain body).substitute map).relabel
          (HoTTRaw.substitute_sigmaCode f a b) (DependentIdentity.substitute_universe f))
        (.sigmaCode (domain.substituteCode map) (body.substituteCodeBody domain.typed target map))
  | identityCode_substitute {Γ : Context n} {Δ : Context m} {a b c : Term n} {f : Sub n m}
      (code : TermDerivation Γ a HoTTRaw.universeType)
      (first : TermDerivation Γ b (HoTTRaw.decode a)) (next : TermDerivation Γ c (HoTTRaw.decode a)) (map : TermTuple Γ Δ f) :
      TermStructuralEq (((TermDerivation.identityCode code first next).substitute map).relabel
          (identityCodeTerm_substitute a b c f) (DependentIdentity.substitute_universe f))
        (.identityCode (code.substituteCode map) (first.substituteDecoded map) (next.substituteDecoded map))
  | variable_project {Γ : Context n} {A : Ty n} (base : WellFormed Γ) (type : Formed Γ A) (i : Fin n) :
      TermStructuralEq (((TermDerivation.var i base).substitute (.project type)).relabel rfl
          (substitute_projection (Γ.lookup i))) (.var i.succ (.snoc base type))
  | variable_pair_last {Γ : Context n} {Δ : Context m} {A : Ty n} {a : Term m} {f : Sub n m}
      (base : WellFormed Γ) (type : Formed Γ A) (map : TermTuple Γ Δ f) (value : TermDerivation Δ a (A.substitute f)) :
      TermStructuralEq (((TermDerivation.var 0 (.snoc base type)).substitute (.pair type map value)).relabel rfl (weaken_snoc A f a)) value
  | variable_pair_earlier {Γ : Context n} {Δ : Context m} {A : Ty n} {a : Term m} {f : Sub n m}
      (base : WellFormed Γ) (type : Formed Γ A) (map : TermTuple Γ Δ f) (value : TermDerivation Δ a (A.substitute f))
      (i : Fin n) :
      TermStructuralEq (((TermDerivation.var i.succ (.snoc base type)).substitute (.pair type map value)).relabel rfl
          (weaken_snoc (Γ.lookup i) f a)) ((TermDerivation.var i base).substitute map)

  | apply {Γ : Context n} {A : Ty n} {B : Ty (n+1)} {f a : Term n}
      (domain : Formed Γ A) (codomain : Formed (Γ.snoc A) B) {first next : TermDerivation Γ f (HoTTRaw.pi A B)}
      {left right : TermDerivation Γ a A} :
      TermStructuralEq first next → TermStructuralEq left right →
      TermStructuralEq (.apply domain codomain first left) (.apply domain codomain next right)
  | lambda {Γ : Context n} {A : Ty n} {B : Ty (n+1)} {body : Term (n+1)}
      (domain : Formed Γ A) (codomain : Formed (Γ.snoc A) B) {first next : TermDerivation (Γ.snoc A) body B} :
      TermStructuralEq first next → TermStructuralEq (.lambda domain codomain first) (.lambda domain codomain next)
  | pair {Γ : Context n} {A : Ty n} {B : Ty (n+1)} {a b : Term n}
      (domain : Formed Γ A) (codomain : Formed (Γ.snoc A) B) {first next : TermDerivation Γ a A}
      {left right : TermDerivation Γ b (B.substitute (Substitution.termSection a))} :
      TermStructuralEq first next → TermStructuralEq left right →
      TermStructuralEq (.pair domain codomain first left) (.pair domain codomain next right)
  | sigmaElim {Γ : Context n} {A : Ty n} {B C : Ty (n+1)} {branch : Term (n+2)} {p : Term n}
      (domain : Formed Γ A) (codomain : Formed (Γ.snoc A) B) (motive : Formed (Γ.snoc (HoTTRaw.sigma A B)) C)
      {first next : TermDerivation ((Γ.snoc A).snoc B) branch (C.substitute (sumBranchMap A B))}
      {left right : TermDerivation Γ p (HoTTRaw.sigma A B)} :
      TermStructuralEq first next → TermStructuralEq left right →
      TermStructuralEq (.sigmaElim domain codomain motive first left) (.sigmaElim domain codomain motive next right)
  | j {Γ : Context n} {A : Ty n} {C : Ty (n+3)} {branch : Term (n+1)} {a b p : Term n}
      (type : Formed Γ A) (motive : Formed (identityContext Γ A) C)
      {first next : TermDerivation (Γ.snoc A) branch (C.substitute (HoTTRaw.identityDiagonal A))}
      {left leftAfter : TermDerivation Γ a A} {right rightAfter : TermDerivation Γ b A}
      {path pathAfter : TermDerivation Γ p (HoTTRaw.identity A a b)} :
      TermStructuralEq first next → TermStructuralEq left leftAfter → TermStructuralEq right rightAfter →
      TermStructuralEq path pathAfter → TermStructuralEq (.j type motive first left right path)
        (.j type motive next leftAfter rightAfter pathAfter)

  | reflTerm (type : Formed Γ A) {first next : TermDerivation Γ a A} :
      TermStructuralEq first next → TermStructuralEq (.refl type first) (.refl type next)
  | piCode {Γ : Context n} {a : Term n} {b : Term (n+1)} {first next : TermDerivation Γ a HoTTRaw.universeType}
      {left right : TermDerivation (Γ.snoc (HoTTRaw.decode a)) b HoTTRaw.universeType} :
      TermStructuralEq first next → TermStructuralEq left right → TermStructuralEq (.piCode first left) (.piCode next right)
  | sigmaCode {Γ : Context n} {a : Term n} {b : Term (n+1)} {first next : TermDerivation Γ a HoTTRaw.universeType}
      {left right : TermDerivation (Γ.snoc (HoTTRaw.decode a)) b HoTTRaw.universeType} :
      TermStructuralEq first next → TermStructuralEq left right → TermStructuralEq (.sigmaCode first left) (.sigmaCode next right)
  | identityCode {Γ : Context n} {code a b : Term n} {first next : TermDerivation Γ code HoTTRaw.universeType}
      {left leftAfter : TermDerivation Γ a (HoTTRaw.decode code)} {right rightAfter : TermDerivation Γ b (HoTTRaw.decode code)} :
      TermStructuralEq first next → TermStructuralEq left leftAfter → TermStructuralEq right rightAfter →
      TermStructuralEq (.identityCode first left right) (.identityCode next leftAfter rightAfter)
  | convert {first next : TermDerivation Γ a A} (equation : TypeEquality Γ A B) :
      TermStructuralEq first next → TermStructuralEq (.convert first equation) (.convert next equation)

  | apply_substitute {Γ : Context n} {Δ : Context m} {A : Ty n} {B : Ty (n+1)} {f a : Term n} {map : Sub n m}
      (domain : Formed Γ A) (codomain : Formed (Γ.snoc A) B) (function : TermDerivation Γ f (HoTTRaw.pi A B))
      (argument : TermDerivation Γ a A) (target : WellFormed Δ) (tuple : TermTuple Γ Δ map) :
      TermStructuralEq
        (((TermDerivation.apply domain codomain function argument).substitute tuple).relabel
          (productApplication_substitute A B f a map) (productResult_substitute B a map))
        (.apply (domain.substitute tuple.typed) (codomain.substitute (tuple.lift target domain).typed)
          ((function.substitute tuple).relabel rfl (piPrincipal_substitute map A B)) (argument.substitute tuple))

  | sigmaElim_substitute {Γ : Context n} {Δ : Context m} {A : Ty n} {B C : Ty (n+1)} {branch : Term (n+2)}
      {p : Term n} {map : Sub n m} (domain : Formed Γ A) (codomain : Formed (Γ.snoc A) B)
      (motive : Formed (Γ.snoc (HoTTRaw.sigma A B)) C)
      (method : TermDerivation ((Γ.snoc A).snoc B) branch (C.substitute (sumBranchMap A B)))
      (principal : TermDerivation Γ p (HoTTRaw.sigma A B)) (target : WellFormed Δ) (tuple : TermTuple Γ Δ map) :
      TermStructuralEq
        (((TermDerivation.sigmaElim domain codomain motive method principal).substitute tuple).relabel
          (HoTTRaw.substitute_sigmaElim map A B C branch p) (productResult_substitute C p map))
        (TermDerivation.sigmaElimReindexed domain codomain motive method principal target tuple)
  | j_substitute {Γ : Context n} {Δ : Context m} {A : Ty n} {C : Ty (n+3)} {branch : Term (n+1)}
      {a b p : Term n} {map : Sub n m} (type : Formed Γ A) (motive : Formed (identityContext Γ A) C)
      (method : TermDerivation (Γ.snoc A) branch (C.substitute (HoTTRaw.identityDiagonal A)))
      (left : TermDerivation Γ a A) (right : TermDerivation Γ b A) (path : TermDerivation Γ p (HoTTRaw.identity A a b))
      (target : WellFormed Δ) (tuple : TermTuple Γ Δ map) :
      TermStructuralEq
        (((TermDerivation.j type motive method left right path).substitute tuple).relabel
          (HoTTRaw.substitute_j map A C branch a b p) (identityResult_substitute C a b p map))
        (TermDerivation.jReindexed type motive method left right path target tuple)

/-- Structural congruence of intrinsic typed term tuples. The
    projection/section generator is restricted to the actual local tuple. -/
inductive TermTupleEq : {n m : Nat} → {Γ : Context n} → {Δ : Context m} → {map : Sub n m} →
    TermTuple Γ Δ map → TermTuple Γ Δ map → Prop where
  | refl (tuple : TermTuple Γ Δ map) : TermTupleEq tuple tuple
  | symm {first next : TermTuple Γ Δ map} : TermTupleEq first next → TermTupleEq next first
  | trans {first middle next : TermTuple Γ Δ map} :
      TermTupleEq first middle → TermTupleEq middle next → TermTupleEq first next
  | compose {Γ : Context n} {Δ : Context m} {X : Context k} {f : Sub n m} {g : Sub m k}
      {first next : TermTuple Γ Δ f} {left right : TermTuple Δ X g} :
      TermTupleEq first next → TermTupleEq left right → TermTupleEq (.compose first left) (.compose next right)
  | pair {Γ : Context n} {Δ : Context m} {A : Ty n} {a : Term m} {f : Sub n m} (type : Formed Γ A)
      {first next : TermTuple Γ Δ f} {left right : TermDerivation Δ a (A.substitute f)} :
      TermTupleEq first next → TermStructuralEq left right → TermTupleEq (.pair type first left) (.pair type next right)

  | lift_congr {Γ : Context n} {Δ : Context m} {map : Sub n m} {A : Ty n} {first next : TermTuple Γ Δ map}
      (target : WellFormed Δ) (type : Formed Γ A) :
      TermTupleEq first next → TermTupleEq (first.lift target type) (next.lift target type)
  | lift_identity {Γ : Context n} {A : Ty n} (base : WellFormed Γ) (type : Formed Γ A) :
      TermTupleEq
        ((((TermTuple.identity base).lift base type).relabelTarget
          (congrArg (Context.snoc Γ) (Expr.substitute_identity A))).relabel Substitution.lift_identity)
        (.identity (.snoc base type))
  | lift_compose {Γ : Context n} {Δ : Context m} {X : Context k} {f : Sub n m} {g : Sub m k} {A : Ty n}
      (first : TermTuple Γ Δ f) (next : TermTuple Δ X g) (middle : WellFormed Δ) (target : WellFormed X) (type : Formed Γ A) :
      TermTupleEq
        ((((first.lift middle type).compose (next.lift target (type.substitute first.typed))).relabelTarget
          (congrArg (Context.snoc X) (Expr.substitute_comp f g A))).relabel (Substitution.lift_thenDo f g).symm)
        ((first.compose next).lift target type)

  | projection_lift {Γ : Context n} {Δ : Context m} {f : Sub n m} {A : Ty n}
      (tuple : TermTuple Γ Δ f) (target : WellFormed Δ) (type : Formed Γ A) :
      TermTupleEq
        (((TermTuple.project type).compose (tuple.lift target type)).relabel (projection_exchange f))
        (tuple.compose (.project (type.substitute tuple.typed)))

  | section_exchange {Γ : Context n} {Δ : Context m} {A : Ty n} {a : Term n} {f : Sub n m}
      (base : WellFormed Γ) (target : WellFormed Δ) (type : Formed Γ A) (head : TermDerivation Γ a A)
      (map : TermTuple Γ Δ f) :
      TermTupleEq
        ((TermTuple.compose (TermTuple.termSection base type head) map).relabel (Substitution.section_exchange f a))
        (.compose (map.lift target type) (TermTuple.termSection target (type.substitute map.typed) (head.substitute map)))
  | liftedProjection_section {Γ : Context n} {A : Ty n} (base : WellFormed Γ) (type : Formed Γ A) :
      TermTupleEq
        ((TermTuple.compose (liftedProjectionTuple base type) (lastSectionTuple base type)).relabel Substitution.lift_projection_section)
        (.identity (.snoc base type))

  | projection_section {Γ : Context n} {A : Ty n} {a : Term n} (base : WellFormed Γ) (type : Formed Γ A)
      (term : TermDerivation Γ a A) :
      TermTupleEq (((TermTuple.project type).compose (TermTuple.termSection base type term)).relabel (Substitution.projection_section a))
        (.identity base)

end

section Recovery

variable {n : Nat} {Γ : Context n}

theorem TermStructuralEq.relabel {a b : Term n} {A B : Ty n} {first next : TermDerivation Γ a A}
    (same : TermStructuralEq first next) (termRead : a = b) (typeRead : A = B) :
    TermStructuralEq (first.relabel termRead typeRead) (next.relabel termRead typeRead) := by
  cases termRead
  cases typeRead
  exact same

/-- Weakening a term tree and supplying a section is structurally the
    identity on that original term tree. -/
theorem termProjection_section {P A : Ty n} {a value : Term n} (base : WellFormed Γ) (type : Formed Γ P)
    (term : TermDerivation Γ a A) (argument : TermDerivation Γ value P) :
    TermStructuralEq
      (((term.substitute (.project type)).substitute (TermTuple.termSection base type argument)).relabel
        (cancel_projection a value) (cancel_projection A value)) term := by
  let first := TermTuple.project type
  let next := TermTuple.termSection base type argument
  let raw := a.substitute_identity
  let result := A.substitute_identity
  let coord := Substitution.projection_section value
  let termRead := (congrArg (fun f => a.substitute f) coord).trans raw
  let typeRead := (congrArg (fun f => A.substitute f) coord).trans result
  have fusion := (TermStructuralEq.fusion term first next).relabel termRead typeRead
  rw [TermDerivation.relabel_trans] at fusion
  have tuples := (TermStructuralEq.substitute (TermStructuralEq.refl term)
    (TermTupleEq.projection_section base type argument)).relabel raw result
  rw [← TermDerivation.substitute_relabel_map, TermDerivation.relabel_trans] at tuples
  exact fusion.trans (tuples.trans (.identity base term))

/-- Reading the actual product head and substituting its introduction
    argument recovers the original lexical application tree by local term
    rules. In particular the dependent codomain is lifted in the general
    application-substitution rule before projection and section cancel. -/
theorem readPiHead_term_roundtrip {A : Ty n} {B : Ty (n+1)} {f a : Term n}
    (base : WellFormed Γ) (domain : Formed Γ A) (codomain : Formed (Γ.snoc A) B)
    (function : TermDerivation Γ f (HoTTRaw.pi A B)) (argument : TermDerivation Γ a A) :
    TermStructuralEq
      (((TermDerivation.readPiHead base domain codomain argument).substitute
        (TermTuple.termSection base (.pi domain codomain) function)).relabel
        (piHead_cut_term A B a f) (piHead_cut_result B a f))
      (.apply domain codomain function argument) := by
  let P := HoTTRaw.pi A B
  let PAt : Formed Γ P := .pi domain codomain
  let extended := WellFormed.snoc base PAt
  let p := projection n
  let prj : TermTuple Γ (Γ.snoc P) p := .project PAt
  let sectionProof := TermTuple.termSection base PAt function
  let value := Substitution.termSection f
  let AAt := domain.substitute prj.typed
  let BAt := codomain.substitute (prj.lift extended domain).typed
  let newestFunction := principalVariable base PAt
  have readPi := piPrincipal_substitute p A B
  let q := newestFunction.relabel rfl readPi
  let supplied := argument.substitute prj
  let app := TermDerivation.apply AAt BAt q supplied
  have headResult : (B.substitute p.lift).substitute (Substitution.termSection (a.substitute p)) = piHeadResult B a := by
    rw [Expr.substitute_comp, lift_termSection]
    rfl
  let current := productApplication_substitute (A.substitute p) (B.substitute p.lift) (newest n) (a.substitute p) value
  let currentType := productResult_substitute (B.substitute p.lift) (a.substitute p) value
  have domainRead := cancel_projection A f
  have codomainRead : (B.substitute p.lift).substitute value.lift = B := cancel_projection_under 1 B f
  have argRead := cancel_projection a f
  have newestRead : (newest n).substitute value = f := rfl
  have restoreTerm : HoTTRaw.apply ((A.substitute p).substitute value) ((B.substitute p.lift).substitute value.lift)
      ((newest n).substitute value) ((a.substitute p).substitute value) = HoTTRaw.apply A B f a := by
    rw [domainRead, codomainRead, newestRead, argRead]
  have restoreType : ((B.substitute p.lift).substitute value.lift).substitute
      (Substitution.termSection ((a.substitute p).substitute value)) = B.substitute (Substitution.termSection a) := by
    rw [codomainRead, argRead]
  let functionAfter := (q.substitute sectionProof).relabel rfl
    (piPrincipal_substitute value (A.substitute p) (B.substitute p.lift))
  let argumentAfter := supplied.substitute sectionProof
  have moved := (TermStructuralEq.apply_substitute AAt BAt q supplied base sectionProof).relabel restoreTerm restoreType
  rw [TermDerivation.relabel_trans] at moved
  have operands := TermDerivation.apply_relabel (AAt.substitute sectionProof.typed) (BAt.substitute (sectionProof.lift base AAt).typed)
    domain codomain functionAfter argumentAfter domainRead codomainRead newestRead argRead restoreTerm restoreType
  rw [operands] at moved
  have functionReturns : TermStructuralEq
      (functionAfter.relabel newestRead
        ((congrArg (fun D => HoTTRaw.pi D ((B.substitute p.lift).substitute value.lift)) domainRead).trans
          (congrArg (HoTTRaw.pi A) codomainRead))) function := by
    unfold functionAfter q
    rw [TermDerivation.relabel_trans, TermDerivation.substitute_relabel, TermDerivation.relabel_trans]
    exact .newest_section base PAt function
  have argumentReturns : TermStructuralEq (argumentAfter.relabel argRead domainRead) argument :=
    termProjection_section base PAt argument function
  change TermStructuralEq (((app.relabel rfl headResult).substitute sectionProof).relabel
    (piHead_cut_term A B a f) (piHead_cut_result B a f)) _
  have headTermRead : HoTTRaw.apply (A.substitute p) (B.substitute p.lift) (newest n) (a.substitute p) =
      piHeadTerm A B a := rfl
  have commute := congrArg (fun term => term.relabel (piHead_cut_term A B a f) (piHead_cut_result B a f))
    (TermDerivation.substitute_relabel headTermRead headResult app sectionProof)
  have transports : (((app.relabel headTermRead headResult).substitute sectionProof).relabel
      (piHead_cut_term A B a f) (piHead_cut_result B a f)) =
      (app.substitute sectionProof).relabel (current.trans restoreTerm) (currentType.trans restoreType) :=
    commute.trans (TermDerivation.relabel_trans (congrArg (fun t => t.substitute value) headTermRead)
      (piHead_cut_term A B a f) (congrArg (fun t => t.substitute value) headResult) (piHead_cut_result B a f)
      (app.substitute sectionProof))
  change TermStructuralEq (((app.relabel headTermRead headResult).substitute sectionProof).relabel
    (piHead_cut_term A B a f) (piHead_cut_result B a f)) _
  rw [transports]
  exact moved.trans (.apply domain codomain functionReturns argumentReturns)

/-- A compiled application read back through the constructive inverse
    is structurally the application of its two reconstructed operands. -/
theorem termRoundtrip_apply {A : Ty n} {B : Ty (n+1)} {f a : Term n}
    (domain : Formed Γ A) (codomain : Formed (Γ.snoc A) B)
    (function : TermDerivation Γ f (HoTTRaw.pi A B)) (argument : TermDerivation Γ a A) :
    TermStructuralEq (TermDerivation.apply domain codomain function argument).compile.toTermDerivation
      (.apply domain codomain function.compile.toTermDerivation argument.compile.toTermDerivation) := by
  let base := formed_context domain
  let head := Proof.piHead base domain codomain argument.compile
  change TermStructuralEq
    ((Proof.cut base (.pi domain codomain) head function.compile).relabel
      (piHead_cut_term A B a f) (piHead_cut_result B a f)).toTermDerivation _
  have relabelRead {b c : Term n} {B D : Ty n} (term : b = c) (type : B = D) (proof : Proof Γ b B) :
      (proof.relabel term type).toTermDerivation = proof.toTermDerivation.relabel term type := by
    cases term
    cases type
    rfl
  rw [relabelRead]
  exact readPiHead_term_roundtrip base domain codomain function.compile.toTermDerivation argument.compile.toTermDerivation

end Recovery
mutual

/-- Term and tuple trees in which the recursive elimination rule can be
    product application. Other introductions and Tarski codes are retained. -/
def TermDerivation.ProductEliminationOnly : ∀ {n} {Γ : Context n} {a : Term n} {A : Ty n}, TermDerivation Γ a A → Prop
  | _, _, _, _, .var _ _ => True
  | _, _, _, _, .lambda _ _ body => TermDerivation.ProductEliminationOnly body
  | _, _, _, _, .apply _ _ function argument => TermDerivation.ProductEliminationOnly function ∧ TermDerivation.ProductEliminationOnly argument
  | _, _, _, _, .pair _ _ first next => TermDerivation.ProductEliminationOnly first ∧ TermDerivation.ProductEliminationOnly next
  | _, _, _, _, .sigmaElim _ _ _ _ _ => False
  | _, _, _, _, .refl _ point => TermDerivation.ProductEliminationOnly point
  | _, _, _, _, .j _ _ _ _ _ _ => False
  | _, _, _, _, .piCode domain codomain => TermDerivation.ProductEliminationOnly domain ∧ TermDerivation.ProductEliminationOnly codomain
  | _, _, _, _, .sigmaCode domain codomain => TermDerivation.ProductEliminationOnly domain ∧ TermDerivation.ProductEliminationOnly codomain
  | _, _, _, _, .identityCode code left right =>
    TermDerivation.ProductEliminationOnly code ∧ TermDerivation.ProductEliminationOnly left ∧ TermDerivation.ProductEliminationOnly right
  | _, _, _, _, .ua _ _ => True
  | _, _, _, _, .substitute term map => TermDerivation.ProductEliminationOnly term ∧ TermTuple.ProductEliminationOnly map
  | _, _, _, _, .convert term _ => TermDerivation.ProductEliminationOnly term
termination_by structural _ _ _ _ tree => tree

def TermTuple.ProductEliminationOnly : ∀ {n m} {Γ : Context n} {Δ : Context m} {map : Sub n m}, TermTuple Γ Δ map → Prop
  | _, _, _, _, _, .identity _ => True
  | _, _, _, _, _, .project _ => True
  | _, _, _, _, _, .empty _ => True
  | _, _, _, _, _, .compose first next => TermTuple.ProductEliminationOnly first ∧ TermTuple.ProductEliminationOnly next
  | _, _, _, _, _, .pair _ earlier value => TermTuple.ProductEliminationOnly earlier ∧ TermDerivation.ProductEliminationOnly value
termination_by structural _ _ _ _ _ tree => tree

end

mutual

/-- The constructive compiler and intrinsic reader recover each term tree
    of the product-elimination fragment, using only local term-side congruence. -/
theorem TermDerivation.roundtrip_product : ∀ {n} {Γ : Context n} {a : Term n} {A : Ty n} (tree : TermDerivation Γ a A),
    tree.ProductEliminationOnly → TermStructuralEq tree.compile.toTermDerivation tree
  | _, _, _, _, .var _ _, _ => .refl _
  | _, _, _, _, .lambda domain codomain body, held => .lambda domain codomain (TermDerivation.roundtrip_product body held)
  | _, _, _, _, .apply domain codomain function argument, held =>
    (termRoundtrip_apply domain codomain function argument).trans
      (.apply domain codomain (TermDerivation.roundtrip_product function held.1) (TermDerivation.roundtrip_product argument held.2))
  | _, _, _, _, .pair domain codomain first next, held =>
    .pair domain codomain (TermDerivation.roundtrip_product first held.1) (TermDerivation.roundtrip_product next held.2)
  | _, _, _, _, .sigmaElim _ _ _ _ _, impossible => False.elim impossible
  | _, _, _, _, .refl type point, held => .reflTerm type (TermDerivation.roundtrip_product point held)
  | _, _, _, _, .j _ _ _ _ _ _, impossible => False.elim impossible
  | _, _, _, _, .piCode domain codomain, held => .piCode (TermDerivation.roundtrip_product domain held.1)
      (TermDerivation.roundtrip_product codomain held.2)
  | _, _, _, _, .sigmaCode domain codomain, held => .sigmaCode (TermDerivation.roundtrip_product domain held.1)
      (TermDerivation.roundtrip_product codomain held.2)
  | _, _, _, _, .identityCode code left right, held => .identityCode (TermDerivation.roundtrip_product code held.1)
      (TermDerivation.roundtrip_product left held.2.1) (TermDerivation.roundtrip_product right held.2.2)
  | _, _, _, _, .ua _ _, _ => .refl _
  | _, _, _, _, .substitute term map, held =>
    .substitute (TermDerivation.roundtrip_product term held.1) (TermTuple.roundtrip_product map held.2)
  | _, _, _, _, .convert term equation, held => .convert equation (TermDerivation.roundtrip_product term held)
termination_by structural _ _ _ _ tree _ => tree

theorem TermTuple.roundtrip_product : ∀ {n m} {Γ : Context n} {Δ : Context m} {map : Sub n m} (tuple : TermTuple Γ Δ map),
    tuple.ProductEliminationOnly → TermTupleEq tuple.compile.toTermTuple tuple
  | _, _, _, _, _, .identity _, _ => .refl _
  | _, _, _, _, _, .project _, _ => .refl _
  | _, _, _, _, _, .empty _, _ => .refl _
  | _, _, _, _, _, .compose first next, held =>
    .compose (TermTuple.roundtrip_product first held.1) (TermTuple.roundtrip_product next held.2)
  | _, _, _, _, _, .pair type earlier value, held =>
    .pair type (TermTuple.roundtrip_product earlier held.1) (TermDerivation.roundtrip_product value held.2)
termination_by structural _ _ _ _ _ tree _ => tree

end

end SyntacticCwF.HoTTSequent
