import CubicalScheduledTowerFields

namespace NatCubical.DependentVectors

open BoundSides (CubeSub)
open SimpleFunctions (Environment OpenNativeCode SymbolicValuation Ty)
open ReadyCuts (Rooted)

universe u

structure CheckedOrdinary (sub : Environment Γ Δ d) (target : SymbolicValuation v d Δ) where
  values : SymbolicValuation v d Γ
  agrees : ∀ {type} (name : SimpleFunctions.Var Γ type), values name = (sub name).evalSymbolic target

theorem CheckedOrdinary.eq_valueEnv {sub : Environment Γ Δ d} {target : SymbolicValuation v d Δ}
    (packed : CheckedOrdinary sub target) :
    @packed.values = (valueEnv sub target : SymbolicValuation v d Γ) :=
  funext fun _ => funext packed.agrees

def compileOrdinaryValues {Δ : List Ty} (target : SymbolicValuation v d Δ) :
    (Γ : List Ty) → (sub : Environment Γ Δ d) → Rooted (ULift.{u} (CheckedOrdinary sub target))
  | [], _ => .atom ⟨⟨(fun {_} name => nomatch name), (fun {_} name => nomatch name)⟩⟩
  | _ :: rest, sub =>
    (compileOrdinaryValues target rest (fun {_} name => sub (.there name))).map fun fields =>
      let head := (sub .here).evalSymbolic target
      ⟨⟨SymbolicValuation.extend (fun {_} name => fields.down.values name) head, fun {_} name => match name with
        | .here => rfl
        | .there earlier => fields.down.agrees earlier⟩⟩

private def extendLocals {ctx : LocalContext Γ d} {head : Family Γ d}
    {numbers : Fin v → Nat} {ordinary : SymbolicValuation v d Γ}
    (previous : LocalValuation numbers ordinary ctx) (value : head.eval numbers ordinary) :
    LocalValuation numbers ordinary (head :: ctx) :=
  fun {_} name => match name with
    | .here => value
    | .there older => previous older

structure CheckedPrefix (ctx : LocalContext Γ d) (sub : Environment Γ Δ d) (numbers : Fin v → Nat)
    (targetOrdinary : SymbolicValuation v d Δ) {target : LocalContext Δ d}
    (targetLocals : LocalValuation numbers targetOrdinary target) (replace : LocalAssignment (ctx.subst sub) target) where
  ordinary : CheckedOrdinary sub targetOrdinary
  locals : LocalValuation numbers ordinary.values ctx
  agrees : ∀ {type} (name : LocalVar ctx type), HEq (locals name)
    ((replace (name.map (Family.subst sub))).eval numbers targetOrdinary targetLocals)

/-- Build the source environment from the oldest declaration onward. Each
    local value is stored at its family over the computed ordinary tuple. -/
def compilePrefix (sub : Environment Γ Δ d) (numbers : Fin v → Nat) (targetOrdinary : SymbolicValuation v d Δ)
    {target : LocalContext Δ d} (targetLocals : LocalValuation numbers targetOrdinary target) :
    (ctx : LocalContext Γ d) → (replace : LocalAssignment (ctx.subst sub) target) →
      Rooted (ULift.{u} (CheckedPrefix ctx sub numbers targetOrdinary targetLocals replace))
  | [], _ =>
    (compileOrdinaryValues targetOrdinary Γ sub).map fun ordinary =>
      ⟨⟨ordinary.down, (fun {_} name => nomatch name), (fun {_} name => nomatch name)⟩⟩
  | head :: rest, replace =>
    (compilePrefix sub numbers targetOrdinary targetLocals rest (fun {_} name => replace (.there name))).map
      fun packed =>
        let fields := packed.down
        let raw := (replace .here).eval numbers targetOrdinary targetLocals
        let fieldType := (head.eval_subst sub numbers targetOrdinary).trans
          (congrArg (fun values : SymbolicValuation v d Γ => head.eval numbers values)
            fields.ordinary.eq_valueEnv.symm)
        ⟨⟨fields.ordinary, extendLocals fields.locals (cast fieldType raw),
          fun {_} name => match name with
            | .here => cast_heq _ _
            | .there older => fields.agrees older⟩⟩

private theorem evaluateWithEqualValuations {ctx : LocalContext Γ d} {numbers : Fin v → Nat}
    {output : SymbolicValuation v d Γ → Type u}
    (evaluate : (ordinary : SymbolicValuation v d Γ) → LocalValuation numbers ordinary ctx → output ordinary)
    {first second : SymbolicValuation v d Γ} (ordinaryEq : @first = @second)
    (before : LocalValuation numbers first ctx) (after : LocalValuation numbers second ctx)
    (localEq : ∀ {type} (name : LocalVar ctx type), HEq (before name) (after name)) :
    HEq (evaluate first before) (evaluate second after) := by
  cases ordinaryEq
  have same : @before = @after := funext fun _ => funext fun name => eq_of_heq (localEq name)
  cases same
  exact HEq.rfl

theorem CheckedPrefix.eval_eq {ctx : LocalContext Γ d} {sub : Environment Γ Δ d} {numbers : Fin v → Nat}
    {ordinary : SymbolicValuation v d Δ} {target : LocalContext Δ d}
    {locals : LocalValuation numbers ordinary target} {replace : LocalAssignment (ctx.subst sub) target}
    (fields : CheckedPrefix ctx sub numbers ordinary locals replace)
    (tower : ObservationTower Γ d ctx) :
    tower.eval numbers fields.ordinary.values fields.locals =
      (tower.substOrdinary sub |>.substLocals replace).eval numbers ordinary locals := by
  rw [ObservationTower.eval_substLocals, ObservationTower.eval_substOrdinary]
  apply eq_of_heq
  apply evaluateWithEqualValuations (output := fun _ => TowerValue)
    (fun values localValues => tower.eval numbers values localValues) fields.ordinary.eq_valueEnv
  intro type name
  exact (fields.agrees name).trans (cast_heq _ _).symm

structure MixedLocalSubstitution (source : LocalContext Γ d) (target : LocalContext Δ e) where
  cube : CubeSub d e
  terms : Environment Γ Δ e
  locals : LocalAssignment ((source.reindex cube).subst terms) target

def MixedLocalSubstitution.applyTower {source : LocalContext Γ d} {target : LocalContext Δ e}
    (sub : MixedLocalSubstitution source target) (tower : ObservationTower Γ d source) :
    ObservationTower Δ e target :=
  ((tower.reindex sub.cube).substOrdinary sub.terms).substLocals sub.locals

def MixedLocalSubstitution.applyLocal {source : LocalContext Γ d} {target : LocalContext Δ e}
    (sub : MixedLocalSubstitution source target) (term : LocalTerm Γ d source family) :
    LocalTerm Δ e target ((family.reindex sub.cube).subst sub.terms) :=
  ((term.reindex sub.cube).substOrdinary sub.terms).substLocals sub.locals

/-- Join the environment and term-field graphs. Specialization of the
    result family uses the ordinary tuple actually stored at the first root. -/
def compileMixedLocal {source : LocalContext Γ d} {target : LocalContext Δ e}
    (term : LocalTerm Γ d source family) (sub : MixedLocalSubstitution source target)
    (numbers : Fin v → Nat) (ordinary : SymbolicValuation v e Δ) (locals : LocalValuation numbers ordinary target) :
    Rooted (((family.reindex sub.cube).subst sub.terms).eval numbers ordinary) :=
  (compilePrefix sub.terms numbers ordinary locals (source.reindex sub.cube) sub.locals).map₂
    (compileLocalFields numbers (term.reindex sub.cube)) fun packed evaluate =>
      let fields := packed.down
      let typeEq := (congrArg (fun values : SymbolicValuation v e Γ => (family.reindex sub.cube).eval numbers values)
        fields.ordinary.eq_valueEnv).trans ((family.reindex sub.cube).eval_subst sub.terms numbers ordinary).symm
      cast typeEq (evaluate fields.ordinary.values fields.locals)

theorem compileMixedLocal_correct {source : LocalContext Γ d} {target : LocalContext Δ e}
    (term : LocalTerm Γ d source family) (sub : MixedLocalSubstitution source target)
    (numbers : Fin v → Nat) (ordinary : SymbolicValuation v e Δ) (locals : LocalValuation numbers ordinary target) :
    (compileMixedLocal term sub numbers ordinary locals).canonical =
      (sub.applyLocal term).eval numbers ordinary locals := by
  unfold compileMixedLocal MixedLocalSubstitution.applyLocal
  rw [Rooted.canonical_map₂, compileLocalFields_correct, LocalTerm.eval_substLocals]
  apply eq_of_heq
  refine HEq.trans (cast_heq _ _) (HEq.trans ?_ ((term.reindex sub.cube).eval_substOrdinary sub.terms numbers ordinary
    (LocalValuation.forAssignment sub.locals locals)).symm)
  apply evaluateWithEqualValuations (output := fun values => (family.reindex sub.cube).eval numbers values)
    (fun values localValues => (term.reindex sub.cube).eval numbers values localValues)
    (compilePrefix sub.terms numbers ordinary locals _ sub.locals).canonical.down.ordinary.eq_valueEnv
  intro type name
  exact ((compilePrefix sub.terms numbers ordinary locals _ sub.locals).canonical.down.agrees name).trans
    (cast_heq _ _).symm

theorem compileMixedLocal_terminal {source : LocalContext Γ d} {target : LocalContext Δ e}
    (term : LocalTerm Γ d source family) (sub : MixedLocalSubstitution source target)
    (numbers : Fin v → Nat) (ordinary : SymbolicValuation v e Δ) (locals : LocalValuation numbers ordinary target)
    {state : ReadyCuts.State (compileMixedLocal term sub numbers ordinary locals).program}
    (reached : ReadyCuts.Reaches (ReadyCuts.initial (compileMixedLocal term sub numbers ordinary locals).program) state)
    (terminal : ReadyCuts.Terminal state) :
    let compiled := compileMixedLocal term sub numbers ordinary locals
    (state.values compiled.root).map (cast compiled.resultType) =
      some ((sub.applyLocal term).eval numbers ordinary locals) :=
  ((compileMixedLocal term sub numbers ordinary locals).terminal_value reached terminal).trans
    (congrArg some (compileMixedLocal_correct term sub numbers ordinary locals))

def compileMixedTower {source : LocalContext Γ d} {target : LocalContext Δ e}
    (tower : ObservationTower Γ d source) (sub : MixedLocalSubstitution source target)
    (numbers : Fin v → Nat) (ordinary : SymbolicValuation v e Δ)
    (locals : LocalValuation numbers ordinary target) : Rooted TowerValue :=
  (compilePrefix sub.terms numbers ordinary locals (source.reindex sub.cube) sub.locals).map₂
    (compileTowerFields numbers (tower.reindex sub.cube)) fun packed evaluate =>
      let fields := packed.down
      evaluate fields.ordinary.values fields.locals

theorem compileMixedTower_correct {source : LocalContext Γ d} {target : LocalContext Δ e}
    (tower : ObservationTower Γ d source) (sub : MixedLocalSubstitution source target)
    (numbers : Fin v → Nat) (ordinary : SymbolicValuation v e Δ) (locals : LocalValuation numbers ordinary target) :
    (compileMixedTower tower sub numbers ordinary locals).canonical =
      (sub.applyTower tower).eval numbers ordinary locals := by
  unfold compileMixedTower
  rw [Rooted.canonical_map₂, compileTowerFields_correct]
  exact (compilePrefix sub.terms numbers ordinary locals _ sub.locals).canonical.down.eval_eq (tower.reindex sub.cube)

theorem compileMixedTower_terminal {source : LocalContext Γ d} {target : LocalContext Δ e}
    (tower : ObservationTower Γ d source) (sub : MixedLocalSubstitution source target)
    (numbers : Fin v → Nat) (ordinary : SymbolicValuation v e Δ) (locals : LocalValuation numbers ordinary target)
    {state : ReadyCuts.State (compileMixedTower tower sub numbers ordinary locals).program}
    (reached : ReadyCuts.Reaches (ReadyCuts.initial (compileMixedTower tower sub numbers ordinary locals).program) state)
    (terminal : ReadyCuts.Terminal state) :
    let compiled := compileMixedTower tower sub numbers ordinary locals
    (state.values compiled.root).map (cast compiled.resultType) =
      some ((sub.applyTower tower).eval numbers ordinary locals) := by
  exact ((compileMixedTower tower sub numbers ordinary locals).terminal_value reached terminal).trans
    (congrArg some (compileMixedTower_correct tower sub numbers ordinary locals))

theorem compileMixedTower_respects {source : LocalContext Γ d} {target : LocalContext Δ e}
    {left right : ObservationTower Γ d source} (same : ObservationTowerDirectedConversion left right)
    (sub : MixedLocalSubstitution source target) (numbers : Fin v → Nat)
    (ordinary : SymbolicValuation v e Δ) (locals : LocalValuation numbers ordinary target) :
    (compileMixedTower left sub numbers ordinary locals).canonical =
      (compileMixedTower right sub numbers ordinary locals).canonical := by
  rw [compileMixedTower_correct, compileMixedTower_correct]
  exact (((same.reindex sub.cube).substOrdinary sub.terms).substLocals sub.locals).eval_eq numbers ordinary locals

namespace Examples

private def sourceIndex : NatIndex [.nat] 1 := .var .here
private def sourceContext : LocalContext [.nat] 1 := [.vec (natSucc sourceIndex), .base .nat]

private def lengthBox : BoundSides.Expr 1 1 :=
  .box (.var 0) (.cons [(0, true)] (.var 0) .empty)

private theorem lengthBoxTyped : BoundSides.Typed lengthBox :=
  BoundSides.Typed.singletonBox [(0, true)] (.var 0) (.var 0) (.var 0) (.var 0)
    (.refl (.var 0))

private def sourceLength : NatIndex [.nat] 1 := .natOp lengthBox lengthBoxTyped (fun _ => sourceIndex)

private def sourceTerm : LocalTerm [.nat] 1 sourceContext (.vec sourceLength) :=
  .replicate sourceLength (.head (.var .here))

private def sourceTower : ObservationTower [.nat] 1 sourceContext := .return sourceTerm

private def replacement : MixedLocalSubstitution sourceContext ([] : LocalContext [] 0) where
  cube := CubeSub.close true
  terms := Environment.single (natSucc natZero)
  locals := fun {_} name => match name with
    | .here => .replicate (natSucc (natSucc natZero)) (.inherited (.base natZero))
    | .there .here => .inherited (.base natZero)

private def emptyOrdinary : SymbolicValuation 0 0 [] := fun {_} name => nomatch name
private def emptyLocals : LocalValuation Fin.elim0 emptyOrdinary ([] : LocalContext [] 0) :=
  fun {_} name => nomatch name

private def graph := compileMixedTower sourceTower replacement Fin.elim0 emptyOrdinary emptyLocals
private def localGraph := compileMixedLocal sourceTerm replacement Fin.elim0 emptyOrdinary emptyLocals

private def localResult : Option (Fin 1 → OpenNativeCode 0 0) :=
  ((ReadyCuts.run (ReadyCuts.initial localGraph.program)).target.values localGraph.root).map
    (cast localGraph.resultType)

private def readsZero : Bool :=
  match localResult with
  | some vector => match (vector 0).code with
    | .zero => true
    | _ => false
  | none => false

example : graph.canonical.type = (Fin 1 → OpenNativeCode 0 0) := by
  unfold graph
  rw [compileMixedTower_correct]
  rfl

private def reordersFields : Bool :=
  let initial := ReadyCuts.initial graph.program
  let (bindings, rest) := (ReadyCuts.run initial).nodes.splitAt 5
  match rest with
  | independent :: rest =>
    match ReadyCuts.replay initial (independent :: (bindings ++ rest)) with
    | some checked => checked.val.pending.isEmpty && (checked.val.values graph.root).isSome
    | none => false
  | [] => false

#guard reordersFields
#guard readsZero

end Examples

end NatCubical.DependentVectors
