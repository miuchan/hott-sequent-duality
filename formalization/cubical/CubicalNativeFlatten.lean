import CubicalMixedReduction
import CubicalSimpleEquations

namespace NatCubical.SimpleFunctions

open BoundSides (Eqn Expr Profile Typed)

/-- An ordinary Nat variable or application at the boundary of a native
    expression. A native operation never occupies one of these slots. -/
inductive NatAtom (Γ : List Ty) (d : Nat) where
  | var : Var Γ .nat → NatAtom Γ d
  | app : Term Γ d (.arrow A .nat) → Term Γ d A → NatAtom Γ d

def NatAtom.term : NatAtom Γ d → Term Γ d .nat
  | .var name => .var name
  | .app function argument => .app function argument

structure NativeFragment (Γ : List Ty) (d : Nat) where
  arity : Nat
  code : Expr arity d
  typed : Typed code
  atoms : Fin arity → NatAtom Γ d

def NativeFragment.term (fragment : NativeFragment Γ d) : Term Γ d .nat :=
  .natOp fragment.code fragment.typed (fun i => (fragment.atoms i).term)

def NativeFragment.atom (leaf : NatAtom Γ d) : NativeFragment Γ d :=
  ⟨1, .var 0, .var 0, fun _ => leaf⟩

private structure AtomFamily (fragments : Fin n → NativeFragment Γ d) where
  arity : Nat
  atoms : Fin arity → NatAtom Γ d
  embedding : ∀ i, Fin (fragments i).arity → Fin arity
  atoms_embedding : ∀ i slot, atoms (embedding i slot) = (fragments i).atoms slot

/-- Concatenate finite input families and retain their inclusion maps. -/
private def collectAtoms : {n : Nat} → (fragments : Fin n → NativeFragment Γ d) → AtomFamily fragments
  | 0, _ => ⟨0, Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | n + 1, fragments =>
    let head := fragments 0
    let tail := collectAtoms (fun i : Fin n => fragments i.succ)
    { arity := head.arity + tail.arity
      atoms := Fin.addCases head.atoms tail.atoms
      embedding := Fin.cases (fun pos => pos.castAdd tail.arity)
        (fun i pos => (tail.embedding i pos).natAdd head.arity)
      atoms_embedding := by
        intro i
        refine Fin.cases (fun pos => ?_) (fun i pos => ?_) i
        · exact Fin.addCases_left pos
        · exact (Fin.addCases_right (tail.embedding i pos)).trans (tail.atoms_embedding i pos) }

private def AtomFamily.insert {fragments : Fin n → NativeFragment Γ d}
    (family : AtomFamily fragments) (i : Fin n) : Expr family.arity d :=
  BoundSides.replace (fun slot => .var (family.embedding i slot)) (fragments i).code

/-- Substitute the native code of each input under every composition binder,
    leaving the ordinary input atoms in a common finite environment. -/
def NativeFragment.assemble (code : Expr n d) (typed : Typed code)
    (fragments : Fin n → NativeFragment Γ d) : NativeFragment Γ d :=
  let family := collectAtoms fragments
  ⟨family.arity, BoundSides.replace family.insert code,
    typed.replaceTerms _ (fun i => (fragments i).typed.replaceTerms _ (fun _ => .var _)),
    family.atoms⟩

private def FragmentAt (Γ : List Ty) (d : Nat) : Ty → Type
  | .nat => NativeFragment Γ d
  | .arrow _ _ => Unit

private def flattenAt : Term Γ d A → FragmentAt Γ d A
  | .var (A := .nat) name => NativeFragment.atom (.var name)
  | .var (A := .arrow _ _) _ => ()
  | .lam _ => ()
  | .app (B := .nat) function argument => NativeFragment.atom (.app function argument)
  | .app (B := .arrow _ _) _ _ => ()
  | .natOp code typed arguments => NativeFragment.assemble code typed (fun i => flattenAt (arguments i))

/-- Flatten the maximal native Nat tree at the root. Applications are
    opaque to this pass even when their arguments contain native trees. -/
def Term.flattenNative (term : Term Γ d .nat) : NativeFragment Γ d := flattenAt term

private theorem closedNat_eq_of_code {a b : ClosedNat d} (same : a.code = b.code) : a = b := by
  cases a
  cases b
  cases same
  rfl

theorem NativeFragment.assemble_denote (code : Expr n d) (typed : Typed code)
    (fragments : Fin n → NativeFragment Γ d) (values : Valuation Γ d) :
    (assemble code typed fragments).term.denote values =
      (.natOp code typed (fun i => (fragments i).term) : Term Γ d .nat).denote values := by
  let family := collectAtoms fragments
  let inputs := fun slot => ((family.atoms slot).term.denote values).code
  apply closedNat_eq_of_code
  change BoundSides.replace inputs (BoundSides.replace family.insert code) =
    BoundSides.replace (fun i => ((fragments i).term.denote values).code) code
  rw [BoundSides.replace_compose]
  apply congrArg (fun env => BoundSides.replace env code)
  funext i
  change BoundSides.replace inputs (BoundSides.replace (fun slot => .var (family.embedding i slot))
      (fragments i).code) =
    BoundSides.replace (fun slot => (((fragments i).atoms slot).term.denote values).code) (fragments i).code
  rw [BoundSides.replace_compose]
  apply congrArg (fun env => BoundSides.replace env (fragments i).code)
  funext slot
  change (((family.atoms (family.embedding i slot)).term).denote values).code = _
  rw [family.atoms_embedding]

private def FlattenSound (values : Valuation Γ d) : (A : Ty) → Term Γ d A → Prop
  | .nat, term => term.flattenNative.term.denote values = term.denote values
  | .arrow _ _, _ => True

private theorem flattenAt_sound (term : Term Γ d A) (values : Valuation Γ d) :
    FlattenSound values A term := by
  induction term with
  | @var _ target _ name => cases target <;> first | rfl | trivial
  | lam body _ => trivial
  | @app _ _ _ target function argument _ _ => cases target <;> first | rfl | trivial
  | natOp code typed arguments ih =>
    change (NativeFragment.assemble code typed (fun i => (arguments i).flattenNative)).term.denote values =
      (Term.natOp code typed arguments).denote values
    rw [NativeFragment.assemble_denote, Term.denote, Term.denote]
    apply congrArg _
    funext i
    exact ih i values

/-- Native-tree splicing preserves the exact closed code under every ordinary
    valuation, even when an atom evaluates to a nontrivial cubical expression. -/
theorem Term.flattenNative_denote (term : Term Γ d .nat) (values : Valuation Γ d) :
    term.flattenNative.term.denote values = term.denote values :=
  flattenAt_sound term values

private theorem betaNormal_natOp (code : Expr n d) (typed : Typed code)
    (arguments : Fin n → Term Γ d .nat) :
    BetaNormal (.natOp code typed arguments) ↔ ∀ i, BetaNormal (arguments i) := by
  constructor
  · intro normal i result move
    exact normal _ (.natArg code typed i move)
  · intro normal result move
    cases move with
    | natArg _ _ index child => exact normal index _ child

private theorem collectAtoms_normal {fragments : Fin n → NativeFragment Γ d}
    (normal : ∀ i slot, BetaNormal ((fragments i).atoms slot).term) :
    ∀ slot, BetaNormal (((collectAtoms fragments).atoms slot).term) := by
  induction n with
  | zero => exact fun slot => Fin.elim0 slot
  | succ n ih =>
    let head := fragments 0
    let tail := collectAtoms (fun i : Fin n => fragments i.succ)
    let inputs : Fin (head.arity + tail.arity) → NatAtom Γ d := Fin.addCases head.atoms tail.atoms
    change ∀ slot, BetaNormal (inputs slot).term
    refine Fin.addCases (motive := fun slot => BetaNormal (inputs slot).term) ?_ ?_
    · intro slot
      simpa only [inputs, Fin.addCases_left] using normal 0 slot
    · intro slot
      simpa only [inputs, Fin.addCases_right] using ih (fun i => normal i.succ) slot

private def FlattenNormal : (A : Ty) → Term Γ d A → Prop
  | .nat, term => BetaNormal term → ∀ slot, BetaNormal ((term.flattenNative.atoms slot).term)
  | .arrow _ _, _ => True

private theorem flattenAt_normal (term : Term Γ d A) : FlattenNormal A term := by
  induction term with
  | @var _ target _ name =>
    cases target with
    | nat => exact fun normal _ => normal
    | arrow => trivial
  | lam => trivial
  | @app _ _ _ target function argument _ _ =>
    cases target with
    | nat => exact fun normal _ => normal
    | arrow => trivial
  | natOp code typed arguments ih =>
    intro normal
    have atoms := fun i => ih i ((betaNormal_natOp code typed arguments).mp normal i)
    exact collectAtoms_normal atoms

theorem Term.flattenNative_normal {term : Term Γ d .nat} (normal : BetaNormal term) :
    BetaNormal term.flattenNative.term :=
  (betaNormal_natOp _ _ _).mpr (flattenAt_normal term normal)

def NativeFragment.prepareOn (fragment : NativeFragment Γ d) (chart : Profile d) :
    NativeFragment Γ d :=
  let sound := BoundSides.chartPreparedValue_sound chart fragment.typed
  ⟨fragment.arity, BoundSides.chartPreparedValue chart fragment.code, sound.typed.right, fragment.atoms⟩

theorem NativeFragment.prepareOn_denote (fragment : NativeFragment Γ d) (chart : Profile d)
    (values : Valuation Γ d) :
    Eqn chart (fragment.term.denote values).code ((fragment.prepareOn chart).term.denote values).code :=
  (BoundSides.chartPreparedValue_sound chart fragment.typed).replaceTerms
    (fun i => ((fragment.atoms i).term.denote values).code)
    (fun i => ((fragment.atoms i).term.denote values).typed)

/-- A root Nat form separates the checked cubical tree from ordinary beta-normal
    inputs. Its chart equation remains valid when the inputs are evaluated. -/
structure NativeHeadNormalization (chart : Profile d) (term : Term Γ d .nat) where
  fragment : NativeFragment Γ d
  betaNormal : BetaNormal fragment.term
  ready : BoundSides.ObservationReady fragment.code
  live : BoundSides.Live fragment.code
  correct : ∀ values : Valuation Γ d,
    Eqn chart (term.denote values).code (fragment.term.denote values).code

def normalizeNativeHead (chart : Profile d) (term : Term Γ d .nat) :
    NativeHeadNormalization chart term := by
  let ordinary := normalizeBeta term
  let flattened := ordinary.result.flattenNative
  refine ⟨flattened.prepareOn chart, ?_, BoundSides.chartPreparedValue_ready chart flattened.typed,
    BoundSides.chartPreparedValue_live chart flattened.code, ?_⟩
  · apply (betaNormal_natOp _ _ _).mpr
    exact flattenAt_normal ordinary.result ordinary.normal
  · intro values
    rw [ordinary.reached.denote_eq values, ← ordinary.result.flattenNative_denote values]
    exact flattened.prepareOn_denote chart values

private def HasOnlyNatInputs (Γ : List Ty) : Prop :=
  ∀ {A B}, Var Γ (.arrow A B) → False

private theorem onlyNat_replicate (v : Nat) : HasOnlyNatInputs (List.replicate v .nat) := by
  intro A B name
  induction v with
  | zero => cases name
  | succ v ih =>
    cases name with
    | there outer => exact ih outer

private theorem app_betaNormal_function {function : Term Γ d (.arrow A B)} {argument : Term Γ d A}
    (normal : BetaNormal (.app function argument)) : BetaNormal function :=
  fun _ child => normal _ (.appFun child)

private def HeadShape : (A : Ty) → Term Γ d A → Prop
  | .nat, _ => True
  | .arrow domain codomain, term => ∃ body : Term (domain :: Γ) d codomain, term = .lam body

private theorem Term.head_of_onlyNatInputs (term : Term Γ d A)
    (context : HasOnlyNatInputs Γ) (normal : BetaNormal term) : HeadShape A term := by
  induction term with
  | @var _ target _ name =>
    cases target with
    | nat => trivial
    | arrow => exact (context name).elim
  | lam body _ => exact ⟨body, rfl⟩
  | app function argument functionIH _ =>
    obtain ⟨body, rfl⟩ := functionIH context (app_betaNormal_function normal)
    exact (normal _ (.head body argument)).elim
  | natOp => trivial

def natVarIndex : {v : Nat} → Var (List.replicate v .nat) .nat → Fin v
  | 0, name => nomatch name
  | _ + 1, .here => 0
  | _ + 1, .there name => (natVarIndex name).succ

theorem natVar_natVarIndex (name : Var (List.replicate v .nat) .nat) : natVar (natVarIndex name) = name := by
  induction v with
  | zero => cases name
  | succ v ih =>
    cases name with
    | here => rfl
    | there previous => exact congrArg Var.there (ih previous)

private theorem onlyNat_no_normal_app {function : Term (List.replicate v .nat) d (.arrow A .nat)}
    {argument : Term (List.replicate v .nat) d A} (normal : BetaNormal (.app function argument)) : False := by
  obtain ⟨body, rfl⟩ := function.head_of_onlyNatInputs (onlyNat_replicate v)
    (app_betaNormal_function normal)
  exact normal _ (.head body argument)

private def NatAtom.openIndex (atom : NatAtom (List.replicate v .nat) d)
    (normal : BetaNormal atom.term) : Fin v := by
  cases atom with
  | var name => exact natVarIndex name
  | app function argument => exact (onlyNat_no_normal_app (function := function) (argument := argument) normal).elim

private theorem NatAtom.openIndex_term (atom : NatAtom (List.replicate v .nat) d)
    (normal : BetaNormal atom.term) : (Term.var (natVar (atom.openIndex normal)) : Term _ d .nat) = atom.term := by
  cases atom with
  | var name => exact congrArg Term.var (natVar_natVarIndex name)
  | app function argument => exact (onlyNat_no_normal_app (function := function) (argument := argument) normal).elim

private theorem NatAtom.openIndex_congr {left right : NatAtom (List.replicate v .nat) d}
    (same : left = right) (leftNormal : BetaNormal left.term) (rightNormal : BetaNormal right.term) :
    left.openIndex leftNormal = right.openIndex rightNormal := by
  cases same
  rfl

def OpenNativeCode.term (value : OpenNativeCode v d) : Term (List.replicate v .nat) d .nat :=
  embedNat value.code value.typed

private def NativeFragment.reifyNatInputs (fragment : NativeFragment (List.replicate v .nat) d)
    (normal : ∀ i, BetaNormal (fragment.atoms i).term) : OpenNativeCode v d :=
  let inputs : Fin fragment.arity → Expr v d := fun i => .var ((fragment.atoms i).openIndex (normal i))
  ⟨BoundSides.replace inputs fragment.code, fragment.typed.replaceTerms inputs (fun _ => .var _)⟩

private theorem NativeFragment.reifyNatInputs_assemble (code : Expr n d) (typed : Typed code)
    (fragments : Fin n → NativeFragment (List.replicate v .nat) d)
    (normal : ∀ i slot, BetaNormal ((fragments i).atoms slot).term) :
    ((assemble code typed fragments).reifyNatInputs (collectAtoms_normal normal)).code =
      BoundSides.replace (fun i => ((fragments i).reifyNatInputs (normal i)).code) code := by
  let family := collectAtoms fragments
  let inputs : Fin family.arity → Expr v d :=
    fun slot => .var ((family.atoms slot).openIndex (collectAtoms_normal normal slot))
  change BoundSides.replace inputs (BoundSides.replace family.insert code) = _
  rw [BoundSides.replace_compose]
  apply congrArg (fun env => BoundSides.replace env code)
  funext i
  change BoundSides.replace inputs (BoundSides.replace (fun slot => .var (family.embedding i slot))
      (fragments i).code) = _
  rw [BoundSides.replace_compose]
  apply congrArg (fun env => BoundSides.replace env (fragments i).code)
  funext slot
  change Expr.var ((family.atoms (family.embedding i slot)).openIndex _) =
    Expr.var (((fragments i).atoms slot).openIndex _)
  exact congrArg Expr.var (NatAtom.openIndex_congr (family.atoms_embedding i slot) _ _)

private theorem NativeFragment.reifyNatInputs_denote (fragment : NativeFragment (List.replicate v .nat) d)
    (normal : ∀ i, BetaNormal (fragment.atoms i).term) (values : Valuation (List.replicate v .nat) d) :
    (fragment.reifyNatInputs normal).term.denote values = fragment.term.denote values := by
  let inputs : Fin fragment.arity → Expr v d := fun i => .var ((fragment.atoms i).openIndex (normal i))
  let actual := fun j : Fin v => (values (natVar j)).code
  apply closedNat_eq_of_code
  change BoundSides.replace actual (BoundSides.replace inputs fragment.code) =
    BoundSides.replace (fun slot => ((fragment.atoms slot).term.denote values).code) fragment.code
  rw [BoundSides.replace_compose]
  apply congrArg (fun env => BoundSides.replace env fragment.code)
  funext slot
  exact congrArg (fun term : Term (List.replicate v .nat) d .nat => (term.denote values).code)
    ((fragment.atoms slot).openIndex_term (normal slot))

private def reifyBetaNormal (term : Term (List.replicate v .nat) d .nat) (normal : BetaNormal term) :
    OpenNativeCode v d :=
  term.flattenNative.reifyNatInputs (flattenAt_normal term normal)

private theorem reifyBetaNormal_congr {left right : Term (List.replicate v .nat) d .nat}
    (leftNormal : BetaNormal left) (rightNormal : BetaNormal right) (same : left = right) :
    reifyBetaNormal left leftNormal = reifyBetaNormal right rightNormal := by
  cases same
  rfl

private theorem reifyBetaNormal_op (code : Expr n d) (typed : Typed code)
    (args : Fin n → Term (List.replicate v .nat) d .nat)
    (normal : BetaNormal (.natOp code typed args)) :
    (reifyBetaNormal (.natOp code typed args) normal).code = BoundSides.replace
      (fun i => (reifyBetaNormal (args i) ((betaNormal_natOp code typed args).mp normal i)).code) code :=
  NativeFragment.reifyNatInputs_assemble code typed (fun i => (args i).flattenNative)
    (fun i => flattenAt_normal (args i) ((betaNormal_natOp code typed args).mp normal i))

/-- A ground term with only Nat free variables can use arbitrary simple functions
    internally. After beta normalization every flattened input is one of those
    variables; repeated inputs use the same index of the original context. -/
def reifyOpenNat (term : Term (List.replicate v .nat) d .nat) : OpenNativeCode v d :=
  let ordinary := normalizeBeta term
  reifyBetaNormal ordinary.result ordinary.normal

theorem reifyOpenNat_denote (term : Term (List.replicate v .nat) d .nat)
    (values : Valuation (List.replicate v .nat) d) : (reifyOpenNat term).term.denote values = term.denote values := by
  let ordinary := normalizeBeta term
  exact ((ordinary.result.flattenNative.reifyNatInputs_denote _ values).trans
    (ordinary.result.flattenNative_denote values)).trans (ordinary.reached.denote_eq values).symm

theorem BetaSteps.reifyOpenNat_eq {left right : Term (List.replicate v .nat) d .nat}
    (path : BetaSteps left right) : reifyOpenNat left = reifyOpenNat right :=
  reifyBetaNormal_congr (normalizeBeta left).normal (normalizeBeta right).normal path.normalForms_eq

private inductive NatTree {Γ : List Ty} {d : Nat} : Term Γ d .nat → Prop
  | var (name : Var Γ .nat) : NatTree (.var name)
  | native (code : Expr n d) (typed : Typed code) {args : Fin n → Term Γ d .nat} :
      (∀ i, NatTree (args i)) → NatTree (.natOp code typed args)

private def NormalNatTree : (A : Ty) → Term Γ d A → Prop
  | .nat, term => HasOnlyNatInputs Γ → BetaNormal term → NatTree term
  | .arrow _ _, _ => True

private theorem normalNatTree (term : Term Γ d A) : NormalNatTree A term := by
  induction term with
  | @var _ target _ name =>
    cases target with
    | nat => exact fun _ _ => .var name
    | arrow => trivial
  | lam => trivial
  | @app _ _ _ target function argument _ _ =>
    cases target with
    | nat =>
      intro context normal
      obtain ⟨body, rfl⟩ := function.head_of_onlyNatInputs context (app_betaNormal_function normal)
      exact (normal _ (.head body argument)).elim
    | arrow => trivial
  | natOp code typed args ih =>
    intro context normal
    exact .native code typed (fun i => ih i context ((betaNormal_natOp code typed args).mp normal i))

def reflectedNat (v d : Nat) : SymbolicValuation v d (List.replicate v .nat) :=
  fun {A} => match A with
  | .nat => fun name => ⟨.var (natVarIndex name), .var _⟩
  | .arrow _ _ => fun name => (onlyNat_replicate v name).elim

private theorem reflectedNat_related (v : Nat) (chart : Profile d) :
    RelatedValuations chart (reflectedNat v d) (reflectedNat v d) := by
  intro A name
  cases A with
  | nat => exact .refl ((reflectedNat v d) name).typed
  | arrow => exact (onlyNat_replicate v name).elim

private theorem NatTree.reify_reflected {term : Term (List.replicate v .nat) d .nat} (tree : NatTree term)
    (normal : BetaNormal term) :
    (reifyBetaNormal term normal).code = (term.evalSymbolic (reflectedNat v d)).code := by
  induction tree with
  | var name => rfl
  | @native _ code typed args _ ih =>
    rw [reifyBetaNormal_op]
    change BoundSides.replace _ code =
      BoundSides.replace (fun i => ((args i).evalSymbolic (reflectedNat v d)).code) code
    congr 1
    funext i
    exact ih i ((betaNormal_natOp code typed args).mp normal i)

theorem reifyOpenNat_reflected (term : Term (List.replicate v .nat) d .nat) :
    reifyOpenNat term = term.evalSymbolic (reflectedNat v d) := by
  let ordinary := normalizeBeta term
  apply OpenNativeCode.ext_code
  rw [ordinary.reached.evalSymbolic_eq (reflectedNat v d)]
  exact (normalNatTree ordinary.result (onlyNat_replicate v) ordinary.normal).reify_reflected ordinary.normal

private theorem NatTree.reify_simpleEq {term : Term (List.replicate v .nat) d .nat} (tree : NatTree term)
    (normal : BetaNormal term) (chart : Profile d) : SimpleEq chart term (reifyBetaNormal term normal).term := by
  induction tree with
  | var name =>
    have input := SimpleEq.input (chart := chart) (natVarIndex name)
      (fun i => (Term.var (natVar i) : Term (List.replicate v .nat) d .nat))
    rw [natVar_natVarIndex] at input
    exact input.symm
  | @native _ code typed args _ ih =>
    let children := fun i => reifyBetaNormal (args i) ((betaNormal_natOp code typed args).mp normal i)
    let inputs := fun i : Fin v => (Term.var (natVar i) : Term (List.replicate v .nat) d .nat)
    have compared := SimpleEq.natArgs (chart := chart) code typed
      (fun i => ih i ((betaNormal_natOp code typed args).mp normal i))
    have fused := SimpleEq.fusion (chart := chart) ⟨code, typed⟩ children inputs
    have readback : reifyBetaNormal (.natOp code typed args) normal =
        OpenNativeCode.instantiate code typed children :=
      OpenNativeCode.ext_code (reifyBetaNormal_op code typed args normal)
    rw [readback]
    exact compared.trans fused

theorem reifyOpenNat_simpleEq (chart : Profile d) (term : Term (List.replicate v .nat) d .nat) :
    SimpleEq chart term (reifyOpenNat term).term := by
  let ordinary := normalizeBeta term
  exact (ordinary.reached.simpleEq chart).trans
    ((normalNatTree ordinary.result (onlyNat_replicate v) ordinary.normal).reify_simpleEq ordinary.normal chart)

theorem SimpleEq.reifyOpenNat_eqn {chart : Profile d} {left right : Term (List.replicate v .nat) d .nat}
    (eq : SimpleEq chart left right) : Eqn chart (reifyOpenNat left).code (reifyOpenNat right).code := by
  rw [reifyOpenNat_reflected, reifyOpenNat_reflected]
  exact eq.evalSymbolic_sound (fun _ member => member) (reflectedNat_related v chart)

theorem NativeStep.simpleEq (chart : Profile d) {left right : Term Γ d A} (step : NativeStep left right) :
    SimpleEq chart left right := by
  induction step with
  | payload code typed args _ => exact .payload (BoundSides.prepareUniform_sound code typed chart) args
  | lam _ ih => exact .lam (ih chart)
  | appFun _ ih => exact .app (ih chart) (.refl _)
  | appArg _ ih => exact .app (.refl _) (ih chart)
  | natArg code typed i _ ih => exact SimpleEq.natArg code typed _ i (ih chart)

theorem MixedSteps.simpleEq (chart : Profile d) {left right : Term Γ d A} (path : MixedSteps left right) :
    SimpleEq chart left right := by
  induction path with
  | refl => exact .refl _
  | more step _ ih =>
    cases step with
    | beta moved => exact (moved.simpleEq chart).trans ih
    | native moved => exact (moved.simpleEq chart).trans ih

theorem MixedSteps.reifyOpenNat_eqn {left right : Term (List.replicate v .nat) d .nat}
    (path : MixedSteps left right) : Eqn [] (reifyOpenNat left).code (reifyOpenNat right).code :=
  (path.simpleEq []).reifyOpenNat_eqn

def checkOpenNativeEqn (chart : Profile d) (left right : Term (List.replicate v .nat) d .nat) : Bool :=
  BoundSides.checkEqn chart (reifyOpenNat left).code (reifyOpenNat right).code

/-- Exact comparison of the two open symbolic cubical interpretations. -/
theorem checkOpenNativeEqn_iff (chart : Profile d) (left right : Term (List.replicate v .nat) d .nat) :
    checkOpenNativeEqn chart left right = true ↔ Eqn chart (reifyOpenNat left).code (reifyOpenNat right).code :=
  BoundSides.checkEqn_iff chart (reifyOpenNat left).typed (reifyOpenNat right).typed

/-- At ground type in a Nat-only free context the executable comparison
    decides the presented source equations, including ordinary eta and
    congruence through functions and through native operations. -/
theorem checkOpenNativeEqn_iff_simpleEq (chart : Profile d) (left right : Term (List.replicate v .nat) d .nat) :
    checkOpenNativeEqn chart left right = true ↔ SimpleEq chart left right := by
  rw [checkOpenNativeEqn_iff]
  constructor
  · intro eq
    have native : SimpleEq chart (reifyOpenNat left).term (reifyOpenNat right).term :=
      .payload eq (fun i => .var (natVar i))
    exact (reifyOpenNat_simpleEq chart left).trans (native.trans (reifyOpenNat_simpleEq chart right).symm)
  · exact SimpleEq.reifyOpenNat_eqn

structure OpenNatReadback (chart : Profile d) (term : Term (List.replicate v .nat) d .nat) where
  result : OpenNativeCode v d
  ready : BoundSides.ObservationReady result.code
  live : BoundSides.Live result.code
  converted : SimpleEq chart term result.term

/-- Eliminate the ordinary cuts and prepare the single reified native code on
    the specified chart. The readback syntax has only original Nat variables
    as actual arguments, and its certificate is a source equality. -/
def readbackOpenNat (chart : Profile d) (term : Term (List.replicate v .nat) d .nat) :
    OpenNatReadback chart term := by
  let value := reifyOpenNat term
  let sound := BoundSides.chartPreparedValue_sound chart value.typed
  exact ⟨⟨_, sound.typed.right⟩, BoundSides.chartPreparedValue_ready chart value.typed,
    BoundSides.chartPreparedValue_live chart value.code,
    (reifyOpenNat_simpleEq chart term).trans (.payload sound (fun i => .var (natVar i)))⟩

theorem MixedSteps.checkOpenNativeEqn {left right : Term (List.replicate v .nat) d .nat}
    (path : MixedSteps left right) (chart : Profile d) : checkOpenNativeEqn chart left right = true :=
  (checkOpenNativeEqn_iff_simpleEq chart left right).mpr (path.simpleEq chart)

theorem checkOpenNativeEqn_denote {chart : Profile d} {left right : Term (List.replicate v .nat) d .nat}
    (equal : checkOpenNativeEqn chart left right = true) (values : Valuation (List.replicate v .nat) d) :
    Eqn chart (left.denote values).code (right.denote values).code := by
  rw [← reifyOpenNat_denote left values, ← reifyOpenNat_denote right values]
  exact ((checkOpenNativeEqn_iff chart left right).mp equal).replaceTerms
    (fun j => (values (natVar j)).code) (fun j => (values (natVar j)).typed)

private def successor (term : Term Γ d .nat) : Term Γ d .nat :=
  .natOp (.succ (.var (0 : Fin 1))) (.succ (.var 0)) (fun _ => term)

private def predecessor (term : Term Γ d .nat) : Term Γ d .nat :=
  .natOp (.pred (.var (0 : Fin 1))) (.pred (.var 0)) (fun _ => term)

-- Both a bound and a free Nat occur. The application argument is an open
-- native successor, so the predecessor is exposed only after beta and splicing.
private def appliedPredecessor : Term [.nat, .nat] 1 .nat :=
  .app (.lam (predecessor (.var .here))) (successor (.var (.there .here)))

#guard checkOpenNativeEqn (v := 2) [] appliedPredecessor (.var (.there .here))
#guard !(checkOpenNativeEqn (v := 2) [] appliedPredecessor (.var .here))

private def boxOnOne : Term [.nat] 1 .nat :=
  let code : Expr 1 1 := .box (.var 0) (.cons [(0, true)] (.var 0) .empty)
  let typed : Typed code := BoundSides.Typed.singletonBox [(0, true)] (.var 0) (.var 0)
    (.var 0) (.var 0) (.refl (.var 0))
  .natOp code typed (fun _ => .var .here)

#guard checkOpenNativeEqn (v := 1) [(0, true)] (predecessor (successor boxOnOne)) (.var .here)
#guard !(checkOpenNativeEqn (v := 1) [] (predecessor (successor boxOnOne)) (.var .here))

end NatCubical.SimpleFunctions
