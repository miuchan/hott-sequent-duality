import CubicalDependentVectors

namespace NatCubical.DependentVectors

open SimpleFunctions (Environment Ty Var)
open BoundSides (CubeSub)

/-- Additional hypotheses whose types are families over the ordinary
    index context. The ordinary and dependent entries share the same cube. -/
abbrev LocalContext (Γ : List Ty) (d : Nat) := List (Family Γ d)

def natWeakening : Environment Γ (.nat :: Γ) d := fun {_} name => .var (.there name)

def Family.weakenNat (family : Family Γ d) : Family (.nat :: Γ) d := family.subst natWeakening

def LocalContext.weakenNat (ctx : LocalContext Γ d) : LocalContext (.nat :: Γ) d :=
  ctx.map Family.weakenNat

def LocalContext.subst (ctx : LocalContext Γ d) (env : Environment Γ Δ d) : LocalContext Δ d :=
  ctx.map (Family.subst env)

def LocalContext.reindex (ctx : LocalContext Γ d) (sub : CubeSub d e) : LocalContext Γ e :=
  ctx.map (Family.reindex sub)

theorem LocalContext.reindex_pair (ctx : LocalContext Γ d)
    (first : CubeSub d e) (next : CubeSub e f) (otherFirst : CubeSub d e') (otherNext : CubeSub e' f)
    (codes : ∀ {n}, ∀ code : BoundSides.Expr n d,
      BoundSides.substituteCube next (BoundSides.substituteCube first code) =
        BoundSides.substituteCube otherNext (BoundSides.substituteCube otherFirst code)) :
    (ctx.reindex first).reindex next = (ctx.reindex otherFirst).reindex otherNext := by
  induction ctx with
  | nil => rfl
  | cons family rest ih =>
    simp only [LocalContext.reindex, List.map_cons] at ih ⊢
    rw [family.reindex_pair first next otherFirst otherNext codes, ih]

theorem LocalContext.reindex_subst (ctx : LocalContext Γ d) (env : Environment Γ Δ d) (sub : CubeSub d e) :
    (ctx.subst env).reindex sub = (ctx.reindex sub).subst (reindexEnv sub env) := by
  unfold LocalContext.subst LocalContext.reindex
  rw [List.map_map, List.map_map]
  congr 1
  funext family
  exact family.reindex_subst env sub

private theorem weaken_is_subst (term : SimpleFunctions.Term Γ d A) :
    term.weaken (B := .nat) = term.subst natWeakening := by
  have law := term.subst_rename Var.there (Environment.identity (Γ := .nat :: Γ))
  rw [SimpleFunctions.Term.subst_identity] at law
  exact law

theorem Family.weakenNat_subst (family : Family Γ d) (env : Environment Γ Δ d) :
    family.weakenNat.subst env.lift = (family.subst env).weakenNat := by
  unfold Family.weakenNat
  rw [Family.subst_comp, Family.subst_comp]
  congr 1
  funext type name
  exact weaken_is_subst (env name)

theorem Family.weakenNat_reindex (family : Family Γ d) (sub : CubeSub d e) :
    family.weakenNat.reindex sub = (family.reindex sub).weakenNat := by
  unfold Family.weakenNat
  rw [Family.reindex_subst]
  rfl

theorem LocalContext.weakenNat_subst (ctx : LocalContext Γ d) (env : Environment Γ Δ d) :
    ctx.weakenNat.subst env.lift = (ctx.subst env).weakenNat := by
  unfold LocalContext.weakenNat LocalContext.subst
  rw [List.map_map, List.map_map]
  congr 1
  funext family
  exact family.weakenNat_subst env

theorem LocalContext.weakenNat_reindex (ctx : LocalContext Γ d) (sub : CubeSub d e) :
    ctx.weakenNat.reindex sub = (ctx.reindex sub).weakenNat := by
  unfold LocalContext.weakenNat LocalContext.reindex
  rw [List.map_map, List.map_map]
  congr 1
  funext family
  exact family.weakenNat_reindex sub

private theorem lift_identity : (Environment.identity.lift : Environment (.nat :: Γ) (.nat :: Γ) d) =
    (Environment.identity : Environment (.nat :: Γ) (.nat :: Γ) d) := by
  funext type name
  cases name <;> rfl

theorem Family.subst_identity (family : Family Γ d) : family.subst Environment.identity = family := by
  induction family with
  | base type => rfl
  | vec index => exact congrArg Family.vec index.subst_identity
  | piNat body ih =>
    simp only [Family.subst, lift_identity, ih]

theorem Family.weakenNat_instantiate (family : Family Γ d) (arg : NatIndex Γ d) :
    family.weakenNat.instantiate arg = family := by
  unfold Family.weakenNat Family.instantiate
  rw [Family.subst_comp]
  exact family.subst_identity

theorem LocalContext.weakenNat_instantiate (ctx : LocalContext Γ d) (arg : NatIndex Γ d) :
    ctx.weakenNat.subst (Environment.single arg) = ctx := by
  unfold LocalContext.weakenNat LocalContext.subst
  rw [List.map_map]
  induction ctx with
  | nil => rfl
  | cons first rest ih =>
    have current : first.weakenNat.subst (Environment.single arg) = first := first.weakenNat_instantiate arg
    simp only [List.map_cons, Function.comp_apply, current, ih]

inductive LocalVar {Γ : List Ty} {d : Nat} : LocalContext Γ d → Family Γ d → Type
  | here : LocalVar (type :: ctx) type
  | there : LocalVar ctx type → LocalVar (other :: ctx) type

def LocalVar.map (f : Family Γ d → Family Δ e) : LocalVar ctx type → LocalVar (ctx.map f) (f type)
  | .here => .here
  | .there old => .there (old.map f)

def LocalVar.position : LocalVar ctx type → Nat
  | .here => 0
  | .there old => old.position + 1

theorem LocalVar.map_position (f : Family Γ d → Family Δ e) (name : LocalVar ctx type) :
    (name.map f).position = name.position := by
  induction name with
  | here => rfl
  | there old ih => exact congrArg Nat.succ ih

private theorem LocalVar.position_inj {left right : LocalVar ctx type} (same : left.position = right.position) :
    left = right := by
  induction left with
  | here =>
    cases right with
    | here => rfl
    | there _ => cases same
  | there old ih =>
    cases right with
    | here => cases same
    | there older => exact congrArg LocalVar.there (ih (Nat.succ.inj same))

theorem LocalVar.heq_of_position {first next : LocalContext Γ d} {a b : Family Γ d}
    {left : LocalVar first a} {right : LocalVar next b} (contexts : first = next) (types : a = b)
    (same : left.position = right.position) : HEq left right := by
  cases contexts
  cases types
  exact heq_of_eq (LocalVar.position_inj same)

/-- Typed terms with actual dependent hypotheses. A Nat lambda remembers
    how the local telescope was weakened under its additional binder. -/
inductive LocalTerm : (Γ : List Ty) → (d : Nat) → LocalContext Γ d → Family Γ d → Type
  | inherited {ctx : LocalContext Γ d} {type : Family Γ d} (term : Term Γ d type) : LocalTerm Γ d ctx type
  | var {ctx : LocalContext Γ d} {type : Family Γ d} (name : LocalVar ctx type) : LocalTerm Γ d ctx type
  | cons (first : LocalTerm Γ d ctx (.base .nat)) (rest : LocalTerm Γ d ctx (.vec length)) :
      LocalTerm Γ d ctx (.vec (natSucc length))
  | head (value : LocalTerm Γ d ctx (.vec (natSucc length))) : LocalTerm Γ d ctx (.base .nat)
  | tail (value : LocalTerm Γ d ctx (.vec (natSucc length))) : LocalTerm Γ d ctx (.vec length)
  | replicate (length : NatIndex Γ d) (value : LocalTerm Γ d ctx (.base .nat)) : LocalTerm Γ d ctx (.vec length)
  | lamOf {lifted : LocalContext (.nat :: Γ) d} {body : Family (.nat :: Γ) d}
      (value : LocalTerm (.nat :: Γ) d lifted body) (extension : ctx.weakenNat = lifted) :
      LocalTerm Γ d ctx (.piNat body)
  | appOf {body : Family (.nat :: Γ) d} {result : Family Γ d}
      (function : LocalTerm Γ d ctx (.piNat body)) (index : NatIndex Γ d)
      (cut : body.instantiate index = result) : LocalTerm Γ d ctx result

def LocalTerm.lam {body : Family (.nat :: Γ) d} (value : LocalTerm (.nat :: Γ) d ctx.weakenNat body) :
    LocalTerm Γ d ctx (.piNat body) := .lamOf value rfl

def LocalTerm.app {body : Family (.nat :: Γ) d} (function : LocalTerm Γ d ctx (.piNat body))
    (index : NatIndex Γ d) : LocalTerm Γ d ctx (body.instantiate index) := .appOf function index rfl

def LocalTerm.substOrdinary (env : Environment Γ Δ d) : LocalTerm Γ d ctx type →
    LocalTerm Δ d (ctx.subst env) (type.subst env)
  | .inherited term => .inherited (term.subst env)
  | .var name => .var (name.map (Family.subst env))
  | .cons first rest => .cons (first.substOrdinary env) (rest.substOrdinary env)
  | .head value => .head (value.substOrdinary env)
  | .tail value => .tail (value.substOrdinary env)
  | .replicate length value => .replicate (length.subst env) (value.substOrdinary env)
  | .lamOf value extension => .lamOf (value.substOrdinary env.lift)
      ((ctx.weakenNat_subst env).symm.trans (congrArg (fun sourceContext => sourceContext.subst env.lift) extension))
  | .appOf (body := body) function index cut => .appOf (function.substOrdinary env) (index.subst env)
      ((body.instantiate_subst index env).symm.trans (congrArg (Family.subst env) cut))

def LocalTerm.reindex (sub : CubeSub d e) : LocalTerm Γ d ctx type →
    LocalTerm Γ e (ctx.reindex sub) (type.reindex sub)
  | .inherited term => .inherited (term.reindex sub)
  | .var name => .var (name.map (Family.reindex sub))
  | .cons first rest => .cons (first.reindex sub) (rest.reindex sub)
  | .head value => .head (value.reindex sub)
  | .tail value => .tail (value.reindex sub)
  | .replicate length value => .replicate (length.reindex sub) (value.reindex sub)
  | .lamOf value extension => .lamOf (value.reindex sub)
      ((ctx.weakenNat_reindex sub).symm.trans (congrArg (fun sourceContext => sourceContext.reindex sub) extension))
  | .appOf (body := body) function index cut => .appOf (function.reindex sub) (index.reindex sub)
      ((body.instantiate_reindex index sub).symm.trans (congrArg (Family.reindex sub) cut))

private theorem inherited_heq {first next : LocalContext Γ d} {a b : Family Γ d}
    {left : Term Γ d a} {right : Term Γ d b} (contexts : first = next) (types : a = b)
    (values : HEq left right) : HEq (LocalTerm.inherited (ctx := first) left) (LocalTerm.inherited (ctx := next) right) := by
  cases contexts
  cases types
  cases values
  rfl

private theorem var_heq {first next : LocalContext Γ d} {a b : Family Γ d}
    {left : LocalVar first a} {right : LocalVar next b} (contexts : first = next) (types : a = b)
    (names : HEq left right) : HEq (LocalTerm.var left) (LocalTerm.var right) := by
  cases contexts
  cases types
  cases names
  rfl

private theorem cons_heq {first next : LocalContext Γ d} {n m : NatIndex Γ d}
    {x : LocalTerm Γ d first (.base .nat)} {y : LocalTerm Γ d next (.base .nat)}
    {xs : LocalTerm Γ d first (.vec n)} {ys : LocalTerm Γ d next (.vec m)}
    (contexts : first = next) (indices : n = m) (heads : HEq x y) (tails : HEq xs ys) :
    HEq (LocalTerm.cons x xs) (LocalTerm.cons y ys) := by
  cases contexts
  cases indices
  cases heads
  cases tails
  rfl

private theorem head_heq {first next : LocalContext Γ d} {n m : NatIndex Γ d}
    {left : LocalTerm Γ d first (.vec (natSucc n))} {right : LocalTerm Γ d next (.vec (natSucc m))}
    (contexts : first = next) (indices : n = m) (values : HEq left right) :
    HEq (LocalTerm.head left) (LocalTerm.head right) := by
  cases contexts
  cases indices
  cases values
  rfl

private theorem tail_heq {first next : LocalContext Γ d} {n m : NatIndex Γ d}
    {left : LocalTerm Γ d first (.vec (natSucc n))} {right : LocalTerm Γ d next (.vec (natSucc m))}
    (contexts : first = next) (indices : n = m) (values : HEq left right) :
    HEq (LocalTerm.tail left) (LocalTerm.tail right) := by
  cases contexts
  cases indices
  cases values
  rfl

private theorem replicate_heq {first next : LocalContext Γ d} {n m : NatIndex Γ d}
    {left : LocalTerm Γ d first (.base .nat)} {right : LocalTerm Γ d next (.base .nat)}
    (contexts : first = next) (indices : n = m) (values : HEq left right) :
    HEq (LocalTerm.replicate n left) (LocalTerm.replicate m right) := by
  cases contexts
  cases indices
  cases values
  rfl

private theorem lamOf_heq {first next : LocalContext Γ d} {a b : LocalContext (.nat :: Γ) d}
    {A B : Family (.nat :: Γ) d} {left : LocalTerm (.nat :: Γ) d a A} {right : LocalTerm (.nat :: Γ) d b B}
    {fixed : first.weakenNat = a} {moved : next.weakenNat = b}
    (contexts : first = next) (lifted : a = b) (types : A = B) (values : HEq left right) :
    HEq (LocalTerm.lamOf left fixed) (LocalTerm.lamOf right moved) := by
  cases contexts
  cases lifted
  cases types
  cases values
  rfl

private theorem appOf_heq {first next : LocalContext Γ d} {A B : Family (.nat :: Γ) d} {X Y : Family Γ d}
    {left : LocalTerm Γ d first (.piNat A)} {right : LocalTerm Γ d next (.piNat B)} {n m : NatIndex Γ d}
    {leftCut : A.instantiate n = X} {rightCut : B.instantiate m = Y}
    (contexts : first = next) (bodies : A = B) (results : X = Y) (indices : n = m) (functions : HEq left right) :
    HEq (LocalTerm.appOf left n leftCut) (LocalTerm.appOf right m rightCut) := by
  cases contexts
  cases bodies
  cases results
  cases indices
  cases functions
  rfl

theorem LocalTerm.reindex_pair (term : LocalTerm Γ d ctx type)
    (first : CubeSub d e) (next : CubeSub e f) (otherFirst : CubeSub d e') (otherNext : CubeSub e' f)
    (codes : ∀ {n}, ∀ code : BoundSides.Expr n d,
      BoundSides.substituteCube next (BoundSides.substituteCube first code) =
        BoundSides.substituteCube otherNext (BoundSides.substituteCube otherFirst code)) :
    HEq ((term.reindex first).reindex next) ((term.reindex otherFirst).reindex otherNext) := by
  induction term with
  | inherited value =>
    exact inherited_heq (LocalContext.reindex_pair _ first next otherFirst otherNext codes)
      (Family.reindex_pair _ first next otherFirst otherNext codes)
      (value.reindex_pair first next otherFirst otherNext codes)
  | var name =>
    rename_i _ _ context family
    have contexts := context.reindex_pair first next otherFirst otherNext codes
    have types := family.reindex_pair first next otherFirst otherNext codes
    exact var_heq contexts types (LocalVar.heq_of_position contexts types
      (left := (name.map (Family.reindex first)).map (Family.reindex next))
      (right := (name.map (Family.reindex otherFirst)).map (Family.reindex otherNext)) (by
        simp only [LocalVar.map_position]))
  | cons head rest ihHead ihRest =>
    exact cons_heq (LocalContext.reindex_pair _ first next otherFirst otherNext codes)
      (simpleTermReindexPair _ first next otherFirst otherNext codes)
      (ihHead first otherFirst codes) (ihRest first otherFirst codes)
  | head value ih =>
    exact head_heq (LocalContext.reindex_pair _ first next otherFirst otherNext codes)
      (simpleTermReindexPair _ first next otherFirst otherNext codes) (ih first otherFirst codes)
  | tail value ih =>
    exact tail_heq (LocalContext.reindex_pair _ first next otherFirst otherNext codes)
      (simpleTermReindexPair _ first next otherFirst otherNext codes) (ih first otherFirst codes)
  | replicate length value ih =>
    exact replicate_heq (LocalContext.reindex_pair _ first next otherFirst otherNext codes)
      (simpleTermReindexPair length first next otherFirst otherNext codes) (ih first otherFirst codes)
  | lamOf value extension ih =>
    exact lamOf_heq (LocalContext.reindex_pair _ first next otherFirst otherNext codes)
      (LocalContext.reindex_pair _ first next otherFirst otherNext codes)
      (Family.reindex_pair _ first next otherFirst otherNext codes) (ih first otherFirst codes)
  | appOf fn index cut ih =>
    exact appOf_heq (LocalContext.reindex_pair _ first next otherFirst otherNext codes)
      (Family.reindex_pair _ first next otherFirst otherNext codes)
      (Family.reindex_pair _ first next otherFirst otherNext codes)
      (simpleTermReindexPair index first next otherFirst otherNext codes) (ih first otherFirst codes)

theorem LocalTerm.reindex_substOrdinary (term : LocalTerm Γ d ctx type) (env : Environment Γ Δ d)
    (sub : CubeSub d e) :
    HEq ((term.substOrdinary env).reindex sub) ((term.reindex sub).substOrdinary (reindexEnv sub env)) := by
  induction term generalizing Δ e with
  | inherited term =>
    exact inherited_heq (LocalContext.reindex_subst _ env sub) (Family.reindex_subst _ env sub) (term.reindex_subst env sub)
  | var name =>
    have names := LocalVar.heq_of_position (LocalContext.reindex_subst _ env sub) (Family.reindex_subst _ env sub)
      (left := (name.map (Family.subst env)).map (Family.reindex sub))
      (right := (name.map (Family.reindex sub)).map (Family.subst (reindexEnv sub env))) (by
        simp only [LocalVar.map_position])
    exact var_heq (LocalContext.reindex_subst _ env sub) (Family.reindex_subst _ env sub) names
  | cons first rest firstIH restIH =>
    exact cons_heq (LocalContext.reindex_subst _ env sub) (SimpleFunctions.Term.reindex_subst _ env sub)
      (firstIH env sub) (restIH env sub)
  | head value ih => exact head_heq (LocalContext.reindex_subst _ env sub) (SimpleFunctions.Term.reindex_subst _ env sub) (ih env sub)
  | tail value ih => exact tail_heq (LocalContext.reindex_subst _ env sub) (SimpleFunctions.Term.reindex_subst _ env sub) (ih env sub)
  | replicate length value ih =>
    exact replicate_heq (LocalContext.reindex_subst _ env sub) (length.reindex_subst env sub) (ih env sub)
  | lamOf value extension ih =>
    simp only [LocalTerm.substOrdinary, LocalTerm.reindex]
    apply lamOf_heq (LocalContext.reindex_subst _ env sub)
    · rw [LocalContext.reindex_subst, reindexEnv_lift]
    · rw [Family.reindex_subst, reindexEnv_lift]
    · rw [← reindexEnv_lift sub env]
      exact ih env.lift sub
  | appOf fn index cut ih =>
    rename_i _ _ _ body result
    have lifted : (body.subst env.lift).reindex sub = (body.reindex sub).subst (Environment.lift (reindexEnv sub env)) := by
      rw [Family.reindex_subst, reindexEnv_lift]
    exact appOf_heq (LocalContext.reindex_subst _ env sub) lifted (Family.reindex_subst result env sub)
      (index.reindex_subst env sub) (ih env sub)

def LocalTerm.castContext {ctx next : LocalContext Γ d} {type : Family Γ d}
    (same : ctx = next) (value : LocalTerm Γ d ctx type) : LocalTerm Γ d next type :=
  same ▸ value

def LocalTerm.castFamily {ctx : LocalContext Γ d} {first next : Family Γ d}
    (same : first = next) (value : LocalTerm Γ d ctx first) : LocalTerm Γ d ctx next :=
  same ▸ value

def LocalVar.castContext {ctx next : LocalContext Γ d} {type : Family Γ d}
    (same : ctx = next) (name : LocalVar ctx type) : LocalVar next type := same ▸ name

/-- Recover the same variable position before applying a family map. -/
def LocalVar.unmap (f : Family Γ d → Family Δ e) : (ctx : LocalContext Γ d) →
    {type : Family Δ e} → LocalVar (ctx.map f) type → Σ old : Family Γ d, { _name : LocalVar ctx old // f old = type }
  | [], _, name => nomatch name
  | first :: _, _, .here => ⟨first, .here, rfl⟩
  | _ :: rest, _, .there name =>
    let ⟨old, previous, same⟩ := LocalVar.unmap f rest name
    ⟨old, .there previous, same⟩

theorem LocalVar.unmap_map (f : Family Γ d → Family Δ e) (name : LocalVar ctx type) :
    LocalVar.unmap f ctx (name.map f) = ⟨type, name, rfl⟩ := by
  induction name with
  | here => rfl
  | there earlier ih =>
    rename_i base current other
    let extend : (Σ old : Family Γ d, { name : LocalVar base old // f old = f current }) →
        (Σ old : Family Γ d, { name : LocalVar (other :: base) old // f old = f current }) :=
      fun data => ⟨data.1, LocalVar.there data.2.val, data.2.property⟩
    exact congrArg extend ih

abbrev LocalAssignment (source target : LocalContext Γ d) :=
  ∀ {type : Family Γ d}, LocalVar source type → LocalTerm Γ d target type

def LocalAssignment.lift {source target : LocalContext Γ d} {under : LocalContext (.nat :: Γ) d}
    (values : LocalAssignment source target) (extension : source.weakenNat = under) :
    LocalAssignment under target.weakenNat := fun {_} name =>
  let ⟨_, position, same⟩ := LocalVar.unmap Family.weakenNat source (name.castContext extension.symm)
  (values position).substOrdinary natWeakening |>.castFamily same

theorem LocalAssignment.lift_map {source target : LocalContext Γ d} (values : LocalAssignment source target)
    (name : LocalVar source type) :
    values.lift rfl (name.map Family.weakenNat) = (values name).substOrdinary natWeakening := by
  let weaken (data : Σ old : Family Γ d, { name : LocalVar source old // old.weakenNat = type.weakenNat }) :
      LocalTerm (.nat :: Γ) d target.weakenNat type.weakenNat :=
    ((values data.2.val).substOrdinary natWeakening).castFamily data.2.property
  exact congrArg weaken (LocalVar.unmap_map Family.weakenNat name)

/-- Substitute dependent hypotheses without treating them as ordinary
    variables in cubical index expressions. Under a Nat binder every
    replacement is weakened over that binder. -/
def LocalTerm.substLocals {source target : LocalContext Γ d} (values : LocalAssignment source target) :
    LocalTerm Γ d source type → LocalTerm Γ d target type
  | .inherited term => .inherited term
  | .var name => values name
  | .cons first rest => .cons (first.substLocals values) (rest.substLocals values)
  | .head value => .head (value.substLocals values)
  | .tail value => .tail (value.substLocals values)
  | .replicate length value => .replicate length (value.substLocals values)
  | .lamOf value extension => .lam (value.substLocals (values.lift extension))
  | .appOf function index cut => .appOf (function.substLocals values) index cut

theorem LocalTerm.substLocals_lam_var {source target : LocalContext Γ d} (values : LocalAssignment source target)
    (name : LocalVar source type) :
    (LocalTerm.lam (.var (name.map Family.weakenNat))).substLocals values =
      LocalTerm.lam ((values name).substOrdinary natWeakening) := by
  simp only [LocalTerm.lam, LocalTerm.substLocals, LocalAssignment.lift_map]
  rfl

def LocalAssignment.single {head : Family Γ d} (argument : LocalTerm Γ d ctx head) :
    LocalAssignment (head :: ctx) ctx := by
  intro type name
  cases name with
  | here => exact argument
  | there earlier => exact .var earlier

def LocalTerm.cutLocal {type head : Family Γ d} (body : LocalTerm Γ d (head :: ctx) type)
    (argument : LocalTerm Γ d ctx head) : LocalTerm Γ d ctx type :=
  body.substLocals (LocalAssignment.single argument)

theorem LocalTerm.cutLocal_here {head : Family Γ d} (argument : LocalTerm Γ d ctx head) :
    LocalTerm.cutLocal (.var .here) argument = argument := rfl

theorem LocalTerm.cutLocal_there {head type : Family Γ d} (name : LocalVar ctx type)
    (argument : LocalTerm Γ d ctx head) : LocalTerm.cutLocal (.var (.there name)) argument = .var name := rfl

/-- The dependent principal cut substitutes the Nat argument into the
    vector hypotheses as well as the result family. -/
def LocalTerm.headCut {body : Family (.nat :: Γ) d}
    (value : LocalTerm (.nat :: Γ) d ctx.weakenNat body) (index : NatIndex Γ d) :
    LocalTerm Γ d ctx (body.instantiate index) :=
  (value.substOrdinary (Environment.single index)).castContext (ctx.weakenNat_instantiate index)

inductive LocalStep {Γ : List Ty} {d : Nat} {ctx : LocalContext Γ d} :
    {type : Family Γ d} → LocalTerm Γ d ctx type → LocalTerm Γ d ctx type → Prop
  | beta {body : Family (.nat :: Γ) d} (value : LocalTerm (.nat :: Γ) d ctx.weakenNat body) (index : NatIndex Γ d) :
      LocalStep ((LocalTerm.lam value).app index) (value.headCut index)
  | headCons (first : LocalTerm Γ d ctx (.base .nat)) (rest : LocalTerm Γ d ctx (.vec length)) :
      LocalStep (.head (.cons first rest)) first
  | tailCons (first : LocalTerm Γ d ctx (.base .nat)) (rest : LocalTerm Γ d ctx (.vec length)) :
      LocalStep (.tail (.cons first rest)) rest

section HypothesisExamples

private def lengthVariable : NatIndex [.nat] d := .var .here
private def nonemptyVector (d : Nat) : Family [.nat] d := .vec (natSucc lengthVariable)

private def projectVariable : LocalTerm [.nat] d [nonemptyVector d] (.base .nat) := .head (.var .here)

private def replacement : LocalTerm [.nat] d [] (nonemptyVector d) :=
  .cons (.inherited (.base lengthVariable)) (.inherited (.replicate lengthVariable (.base lengthVariable)))

example (d : Nat) : LocalStep ((projectVariable (d := d)).cutLocal replacement) (.inherited (.base lengthVariable)) :=
  .headCons _ _

private def boundVectorContext (d : Nat) : LocalContext [.nat] d := [nonemptyVector d]

private def repeatHeadBody : LocalTerm [.nat, .nat] d (boundVectorContext d).weakenNat (.vec (.var .here)) :=
  .replicate (.var .here) (.head (.var .here))

private def repeatHead : LocalTerm [.nat] d (boundVectorContext d) (.piNat (.vec (.var .here))) :=
  .lam repeatHeadBody

/-- The length of the result comes from the numeric argument, whereas its
    elements come from an independent vector hypothesis in the telescope. -/
example (index : NatIndex [.nat] d) : LocalStep (repeatHead.app index) (repeatHeadBody.headCut index) :=
  .beta _ _

end HypothesisExamples

theorem LocalContext.subst_comp (ctx : LocalContext Γ d) (first : Environment Γ Δ d)
    (next : Environment Δ Θ d) :
    (ctx.subst first).subst next = ctx.subst (fun {_} name => (first name).subst next) := by
  unfold LocalContext.subst
  rw [List.map_map]
  induction ctx with
  | nil => rfl
  | cons family rest ih =>
    simp only [List.map_cons, Function.comp_apply, Family.subst_comp, ih]

private theorem ordinaryLift_comp (first : Environment Γ Δ d) (next : Environment Δ Θ d) :
    (fun {T} (name : Var (.nat :: Γ) T) => (first.lift name).subst next.lift) =
      (Environment.lift (fun {_} name => (first name).subst next) :
        Environment (.nat :: Γ) (.nat :: Θ) d) := by
  funext type name
  cases name with
  | here => rfl
  | there earlier => exact (first earlier).subst_weaken next

/-- Simultaneous ordinary substitutions compose on all local terms and
    telescope variables, with the exact indexed context and family laws. -/
theorem LocalTerm.substOrdinary_comp (term : LocalTerm Γ d ctx type) (first : Environment Γ Δ d)
    (next : Environment Δ Θ d) :
    HEq ((term.substOrdinary first).substOrdinary next)
      (term.substOrdinary (fun {_} name => (first name).subst next)) := by
  induction term generalizing Δ Θ with
  | inherited term =>
    exact inherited_heq (LocalContext.subst_comp _ first next) (Family.subst_comp _ first next)
      (term.subst_comp first next)
  | var name =>
    have names := LocalVar.heq_of_position (LocalContext.subst_comp _ first next) (Family.subst_comp _ first next)
      (left := (name.map (Family.subst first)).map (Family.subst next))
      (right := name.map (Family.subst (fun {_} prior => (first prior).subst next))) (by
        simp only [LocalVar.map_position])
    exact var_heq (LocalContext.subst_comp _ first next) (Family.subst_comp _ first next) names
  | cons element rest firstIH restIH =>
    exact cons_heq (LocalContext.subst_comp _ first next) (SimpleFunctions.Term.subst_comp _ first next)
      (firstIH first next) (restIH first next)
  | head value ih =>
    exact head_heq (LocalContext.subst_comp _ first next) (SimpleFunctions.Term.subst_comp _ first next) (ih first next)
  | tail value ih =>
    exact tail_heq (LocalContext.subst_comp _ first next) (SimpleFunctions.Term.subst_comp _ first next) (ih first next)
  | replicate length value ih =>
    exact replicate_heq (LocalContext.subst_comp _ first next) (length.subst_comp first next) (ih first next)
  | lamOf value extension ih =>
    simp only [LocalTerm.substOrdinary]
    apply lamOf_heq (LocalContext.subst_comp _ first next)
    · rw [LocalContext.subst_comp, ordinaryLift_comp]
    · rw [Family.subst_comp, ordinaryLift_comp]
    · rw [← ordinaryLift_comp first next]
      exact ih first.lift next.lift
  | appOf function index cut ih =>
    rename_i _ _ _ body result
    have lifted : (body.subst first.lift).subst next.lift =
        body.subst (Environment.lift (fun {_} name => (first name).subst next)) := by
      rw [Family.subst_comp, ordinaryLift_comp]
    exact appOf_heq (LocalContext.subst_comp _ first next) lifted (Family.subst_comp result first next)
      (index.subst_comp first next) (ih first next)

theorem LocalTerm.castContext_heq {ctx next : LocalContext Γ d} {type : Family Γ d}
    (term : LocalTerm Γ d ctx type) (same : ctx = next) :
    HEq (term.castContext same) term := by
  cases same
  rfl

theorem LocalTerm.castFamily_heq {ctx : LocalContext Γ d} {first next : Family Γ d}
    (term : LocalTerm Γ d ctx first) (same : first = next) :
    HEq (term.castFamily same) term := by
  cases same
  rfl

theorem LocalTerm.substOrdinary_comp_cast (term : LocalTerm Γ d ctx type) (first : Environment Γ Δ d)
    (next : Environment Δ Θ d) :
    LocalTerm.castFamily (Family.subst_comp type first next)
      (((term.substOrdinary first).substOrdinary next).castContext (LocalContext.subst_comp ctx first next)) =
        term.substOrdinary (fun {_} name => (first name).subst next) :=
  eq_of_heq ((LocalTerm.castFamily_heq _ _).trans
    ((LocalTerm.castContext_heq _ _).trans (term.substOrdinary_comp first next)))

theorem LocalTerm.substOrdinary_castContext {ctx next : LocalContext Γ d} {type : Family Γ d}
    (term : LocalTerm Γ d ctx type) (same : ctx = next) (env : Environment Γ Δ d) :
    (term.castContext same).substOrdinary env =
      (term.substOrdinary env).castContext (congrArg (fun c => c.subst env) same) := by
  cases same
  rfl

theorem LocalTerm.substOrdinary_castFamily {ctx : LocalContext Γ d} {first next : Family Γ d}
    (term : LocalTerm Γ d ctx first) (same : first = next) (env : Environment Γ Δ d) :
    (term.castFamily same).substOrdinary env =
      (term.substOrdinary env).castFamily (congrArg (Family.subst env) same) := by
  cases same
  rfl

private theorem ordinarySingle_comp (index : NatIndex Γ d) (env : Environment Γ Δ d) :
    (fun {T} (name : Var (.nat :: Γ) T) => ((Environment.single index) name).subst env) =
      (fun {T} (name : Var (.nat :: Γ) T) =>
        (env.lift name).subst (Environment.single (index.subst env))) := by
  funext type name
  exact SimpleFunctions.beta_subst (.var name) index env

/-- Substituting before or after a local head cut gives the same term
    with the corresponding telescope transports. -/
theorem LocalTerm.headCut_substOrdinary {ctx : LocalContext Γ d} {body : Family (.nat :: Γ) d}
    (value : LocalTerm (.nat :: Γ) d ctx.weakenNat body) (index : NatIndex Γ d)
    (env : Environment Γ Δ d) :
    HEq ((value.headCut index).substOrdinary env)
      (((value.substOrdinary env.lift).castContext (ctx.weakenNat_subst env)).headCut (index.subst env)) := by
  unfold LocalTerm.headCut
  erw [LocalTerm.substOrdinary_castContext, LocalTerm.substOrdinary_castContext]
  refine (LocalTerm.castContext_heq _ _).trans ?_
  refine (value.substOrdinary_comp (Environment.single index) env).trans ?_
  rw [ordinarySingle_comp index env]
  refine (value.substOrdinary_comp env.lift (Environment.single (index.subst env))).symm.trans ?_
  exact ((LocalTerm.castContext_heq _ _).trans (LocalTerm.castContext_heq _ _)).symm

theorem LocalTerm.headCut_substOrdinary_cast {ctx : LocalContext Γ d} {body : Family (.nat :: Γ) d}
    (value : LocalTerm (.nat :: Γ) d ctx.weakenNat body) (index : NatIndex Γ d)
    (env : Environment Γ Δ d) :
    ((value.headCut index).substOrdinary env).castFamily (body.instantiate_subst index env) =
      ((value.substOrdinary env.lift).castContext (ctx.weakenNat_subst env)).headCut (index.subst env) :=
  eq_of_heq ((LocalTerm.castFamily_heq _ _).trans (value.headCut_substOrdinary index env))

/-- The cut law for arbitrary exact lambda and application witnesses. -/
theorem LocalTerm.lamOf_headCut_substOrdinary {ctx : LocalContext Γ d}
    {lifted : LocalContext (.nat :: Γ) d} {body : Family (.nat :: Γ) d} {result : Family Γ d}
    (value : LocalTerm (.nat :: Γ) d lifted body) (extension : ctx.weakenNat = lifted)
    (index : NatIndex Γ d) (cut : body.instantiate index = result) (env : Environment Γ Δ d) :
    (((value.castContext extension.symm).headCut index).castFamily cut).substOrdinary env =
      (((value.substOrdinary env.lift).castContext
          (((ctx.weakenNat_subst env).symm.trans
            (congrArg (fun sourceContext => sourceContext.subst env.lift) extension)).symm)).headCut
        (index.subst env)).castFamily
          ((body.instantiate_subst index env).symm.trans (congrArg (Family.subst env) cut)) := by
  cases extension
  cases cut
  exact eq_of_heq ((value.headCut_substOrdinary index env).trans (LocalTerm.castFamily_heq _ _).symm)

theorem LocalContext.subst_identity (ctx : LocalContext Γ d) : ctx.subst Environment.identity = ctx := by
  unfold LocalContext.subst
  induction ctx with
  | nil => rfl
  | cons family rest ih => simp only [List.map_cons, Family.subst_identity, ih]

theorem LocalTerm.substOrdinary_identity (term : LocalTerm Γ d ctx type) :
    HEq (term.substOrdinary Environment.identity) term := by
  induction term with
  | inherited term =>
    exact inherited_heq (LocalContext.subst_identity _) (Family.subst_identity _) term.subst_identity
  | var name =>
    have names := LocalVar.heq_of_position (LocalContext.subst_identity _) (Family.subst_identity _)
      (left := name.map (Family.subst Environment.identity)) (right := name)
      (LocalVar.map_position _ _)
    exact var_heq (LocalContext.subst_identity _) (Family.subst_identity _) names
  | cons first rest ihFirst ihRest =>
    exact cons_heq (LocalContext.subst_identity _) (SimpleFunctions.Term.subst_identity _) ihFirst ihRest
  | head value ih => exact head_heq (LocalContext.subst_identity _) (SimpleFunctions.Term.subst_identity _) ih
  | tail value ih => exact tail_heq (LocalContext.subst_identity _) (SimpleFunctions.Term.subst_identity _) ih
  | replicate length value ih => exact replicate_heq (LocalContext.subst_identity _) length.subst_identity ih
  | lamOf value extension ih =>
    simp only [LocalTerm.substOrdinary]
    apply lamOf_heq (LocalContext.subst_identity _)
    · rw [lift_identity]
      exact LocalContext.subst_identity _
    · rw [lift_identity]
      exact Family.subst_identity _
    · rw [lift_identity]
      exact ih
  | appOf function index cut ih =>
    rename_i _ _ _ body result
    have families : body.subst Environment.identity.lift = body := by
      rw [lift_identity]
      exact Family.subst_identity _
    exact appOf_heq (LocalContext.subst_identity _) families (Family.subst_identity result) index.subst_identity ih

end NatCubical.DependentVectors
