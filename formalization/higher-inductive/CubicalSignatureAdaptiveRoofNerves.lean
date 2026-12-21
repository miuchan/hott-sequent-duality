import CubicalSignatureAdaptiveRoofLocalization

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves

open Signature LedgerIteration ConstructorCharts ScheduledTarget
open RoofLocalization (Functor Transformation)
open DeclarativeRaw.Named (Names)
open RawPrefixRecovery.Models (Rows)

universe m u v w x

namespace Nerve

def identity (D : SortCategory.{u,v}) : Functor D D where
  obj := id
  map := id
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The (n)-simplex is the nonempty finite ordinal `[0,n]`.
    Its arrows are the order proofs, raised into the category's hom type. -/
abbrev ordinal (n : Nat) : SortCategory.{0,0} where
  Obj := Fin (n+1)
  Hom a b := PLift (a ≤ b)
  id _ := ⟨Nat.le_refl _⟩
  thenDo first next := ⟨Nat.le_trans first.down next.down⟩
  id_then _ := Subsingleton.elim _ _
  then_id _ := Subsingleton.elim _ _
  assoc _ _ _ := Subsingleton.elim _ _

structure OrdinalMap (small large : Nat) where
  value : Fin (small+1) → Fin (large+1)
  mono : ∀ {a b}, a ≤ b → value a ≤ value b

namespace OrdinalMap

def identity (n : Nat) : OrdinalMap n n := ⟨id, id⟩

def comp {a b c : Nat} (first : OrdinalMap a b) (next : OrdinalMap b c) : OrdinalMap a c :=
  ⟨next.value ∘ first.value, fun arrow => next.mono (first.mono arrow)⟩

def functor {a b : Nat} (map : OrdinalMap a b) : Functor (ordinal a) (ordinal b) where
  obj := map.value
  map arrow := ⟨map.mono arrow.down⟩
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

end OrdinalMap

abbrev Simplex (D : SortCategory.{u,v}) (n : Nat) := Functor (ordinal n) D

def restrict {D : SortCategory.{u,v}} {a b : Nat} (simplex : Simplex D b) (map : OrdinalMap a b) : Simplex D a :=
  map.functor.comp simplex

theorem restrict_id {D : SortCategory.{u,v}} {n : Nat} (simplex : Simplex D n) :
    restrict simplex (OrdinalMap.identity n) = simplex := rfl

theorem restrict_comp {D : SortCategory.{u,v}} {a b c : Nat}
    (simplex : Simplex D c) (first : OrdinalMap b c) (next : OrdinalMap a b) :
    restrict (restrict simplex first) next = restrict simplex (next.comp first) := rfl

def map {D : SortCategory.{u,v}} {E : SortCategory.{w,x}} {n : Nat} (functor : Functor D E)
    (simplex : Simplex D n) : Simplex E n :=
  simplex.comp functor

theorem map_restrict {D : SortCategory.{u,v}} {E : SortCategory.{w,x}} {a b : Nat}
    (functor : Functor D E) (simplex : Simplex D b) (shape : OrdinalMap a b) :
    map functor (restrict simplex shape) = restrict (map functor simplex) shape := rfl

def restrictTransformation {D : SortCategory.{u,v}} {a b : Nat} {first next : Simplex D b}
    (change : Transformation first next) (shape : OrdinalMap a b) :
    Transformation (restrict first shape) (restrict next shape) where
  component vertex := change.component (shape.value vertex)
  natural arrow := change.natural (shape.functor.map arrow)

end Nerve

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token Root Label : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  {table : Table SortLabel VarLabel Token Root Label} {header : Table.Checked sorts table}
  {body : Body (J := J) table} {I : Type m} {parts : I → Prefix (C := C) header body}
  (covers : Cover header body parts) (cof : Cofibrations) {X Y : Diagram.{m,m,m} J}
  (source : Rows (C := C) header.signature X) (target : Rows (C := C) header.signature Y)

set_option hygiene false in
local notation "Whole" => WholeRoof (sortEq := sortEq) covers cof source target
set_option hygiene false in
local notation "Pieces" => OverlapRoof (sortEq := sortEq) covers cof source target
set_option hygiene false in
local notation "View" => restrictRoof (sortEq := sortEq) covers cof source target
set_option hygiene false in
local notation "Realize" => assembleRoof (sortEq := sortEq) covers cof source target

abbrev WholeHom (a b : Whole) := Refinement covers a.2 b.2
abbrev PieceHom (a b : Pieces) := Refinement covers (Realize a).2 (Realize b).2

namespace WholeHom

variable {cof source target}
  {a b c : WholeRoof (sortEq := sortEq) covers cof source target}

noncomputable def comp (first : WholeHom covers cof source target a b) (next : WholeHom covers cof source target b c) :
    WholeHom covers cof source target a c where
  value := composeMap first.value next.value
  carries := composeRows first.carries next.carries
  left := (congrArg (composeMap first.value) next.left).trans first.left
  right := (congrArg (composeMap first.value) next.right).trans first.right
  leftRows op row := (next.leftRows op (first.carries.row row)).trans (first.leftRows op row)
  rightRows op row := (next.rightRows op (first.carries.row row)).trans (first.rightRows op row)

theorem ext {first next : WholeHom covers cof source target a b} (carrier : first.value = next.value)
    (rows : ∀ op entry, first.carries.row (op := op) entry = next.carries.row (op := op) entry) : first = next := by
  cases first with
  | mk f rowsF leftF rightF leftRowsF rightRowsF =>
    cases next with
    | mk g rowsG leftG rightG leftRowsG rightRowsG =>
      change f = g at carrier
      subst g
      cases rowsF with
      | mk first inputs outputs =>
        cases rowsG with
        | mk next otherInputs otherOutputs =>
          have same : @first = @next := funext fun op => funext (rows op)
          cases same
          rfl

end WholeHom

/-- The actual category of global roofs and strict refinements,
    before identifying any arrows or any roofs in the zigzag quotient. -/
noncomputable def wholeCategory (sortEq : DecidableEq J.Obj) : SortCategory.{m+1,m} where
  Obj := Whole
  Hom := WholeHom covers cof source target
  id a := Refinement.identity covers a.2
  thenDo := WholeHom.comp covers
  id_then _ := rfl
  then_id _ := rfl
  assoc _ _ _ := rfl

abbrev OverlapHom (a b : Pieces) :=
  LocalRefinement covers (Realize a).2 (Realize b).2

namespace OverlapHom

variable {cof source target}
  {a b c : OverlapRoof (sortEq := sortEq) covers cof source target}

noncomputable def assemble (move : OverlapHom covers cof source target a b) :
    WholeHom covers cof source target (Realize a) (Realize b) :=
  LocalRefinement.assemble covers _ _ move

noncomputable def restrict (move : WholeHom covers cof source target (Realize a) (Realize b)) :
    OverlapHom covers cof source target a b :=
  Refinement.restrict covers _ _ move

theorem assembles (move : WholeHom covers cof source target (Realize a) (Realize b)) :
    assemble covers (restrict covers move) = move :=
  move.assemble_restrict covers _ _

theorem restricts (move : OverlapHom covers cof source target a b) :
    restrict covers (assemble covers move) = move :=
  move.restrict_assemble covers _ _

theorem assemble_injective {first next : OverlapHom covers cof source target a b}
    (equal : assemble covers first = assemble covers next) : first = next :=
  (restricts covers first).symm.trans ((congrArg (restrict covers) equal).trans (restricts covers next))

end OverlapHom

/-- Morphisms between compatible local roofs are actual compatible
    local strict refinements. Their compositions retain the same
    underlying maps and their exact per-piece restrictions. -/
noncomputable def overlapCategory (sortEq : DecidableEq J.Obj) : SortCategory.{m+1,m} where
  Obj := Pieces
  Hom := OverlapHom covers cof source target
  id a := OverlapHom.restrict covers (Refinement.identity covers (Realize a).2)
  thenDo first next := OverlapHom.restrict covers
    (WholeHom.comp covers (OverlapHom.assemble covers first) (OverlapHom.assemble covers next))
  id_then move := by
    apply OverlapHom.assemble_injective covers
    simp only [OverlapHom.assembles]
    rfl
  then_id move := by
    apply OverlapHom.assemble_injective covers
    simp only [OverlapHom.assembles]
    rfl
  assoc first next last := by
    apply OverlapHom.assemble_injective covers
    simp only [OverlapHom.assembles]
    rfl

set_option hygiene false in
local notation "Global" => wholeCategory covers cof source target sortEq
set_option hygiene false in
local notation "Local" => overlapCategory covers cof source target sortEq

noncomputable def reassemble : Functor Local Global where
  obj := Realize
  map := OverlapHom.assemble covers
  map_id _ := OverlapHom.assembles covers _
  map_comp _ _ := OverlapHom.assembles covers _

section Transport

variable {D : SortCategory.{u,v}} {E : SortCategory.{w,x}}

private def transport {a b a' b' : D.Obj} (sameA : a = a') (sameB : b = b') (arrow : D.Hom a b) :
    D.Hom a' b' :=
  sameA ▸ sameB ▸ arrow

private theorem transport_id {a a' : D.Obj} (same : a = a') :
    transport (D := D) same same (D.id a) = D.id a' := by
  cases same
  rfl

private theorem transport_comp {a a' b b' c c' : D.Obj}
    (atA : a = a') (atB : b = b') (atC : c = c') (first : D.Hom a b) (next : D.Hom b c) :
    transport (D := D) atA atC (D.thenDo first next) =
      D.thenDo (transport (D := D) atA atB first) (transport (D := D) atB atC next) := by
  cases atA
  cases atB
  cases atC
  rfl

private theorem transport_inverse {a a' b b' : D.Obj} (atA : a = a') (atB : b = b') (arrow : D.Hom a b) :
    transport (D := D) atA.symm atB.symm (transport (D := D) atA atB arrow) = arrow := by
  cases atA
  cases atB
  rfl

private theorem map_transport (F : Functor D E) {a a' b b' : D.Obj}
    (atA : a = a') (atB : b = b') (arrow : D.Hom a b) :
    F.map (transport (D := D) atA atB arrow) =
      transport (D := E) (congrArg F.obj atA) (congrArg F.obj atB) (F.map arrow) := by
  cases atA
  cases atB
  rfl

private theorem functor_ext {F G : Functor D E} (same : F.obj = G.obj)
    (arrows : ∀ {a b} (arrow : D.Hom a b),
      transport (D := E) (congrFun same a) (congrFun same b) (F.map arrow) = G.map arrow) : F = G := by
  cases F
  cases G
  cases same
  refine Functor.ext rfl (heq_of_eq ?_)
  funext a b arrow
  exact arrows arrow

end Transport

private theorem whole_round (roof : Whole) : Realize (View roof) = roof :=
  assemble_restrict_roof (sortEq := sortEq) covers cof source target roof

private theorem piece_round (roof : Pieces) : View (Realize roof) = roof :=
  restrict_assemble_roof (sortEq := sortEq) covers cof source target roof

noncomputable def restrict : Functor Global Local where
  obj := View
  map {a b} arrow := OverlapHom.restrict covers
    (transport (D := Global)
      (whole_round covers cof source target a).symm (whole_round covers cof source target b).symm arrow)
  map_id a := congrArg (OverlapHom.restrict covers) (transport_id (D := Global) (whole_round covers cof source target a).symm)
  map_comp {a b c} first next := by
    apply OverlapHom.assemble_injective covers
    simp only [overlapCategory, OverlapHom.assembles]
    exact transport_comp (D := Global) (whole_round covers cof source target a).symm
      (whole_round covers cof source target b).symm (whole_round covers cof source target c).symm first next

theorem reassemble_restrict :
    (restrict covers cof source target).comp (reassemble covers cof source target) = Nerve.identity Global := by
  refine functor_ext (funext (whole_round covers cof source target)) ?_
  intro a b arrow
  change transport (D := Global) (whole_round covers cof source target a) (whole_round covers cof source target b)
    (OverlapHom.assemble covers (OverlapHom.restrict covers
      (transport (D := Global)
        (whole_round covers cof source target a).symm (whole_round covers cof source target b).symm arrow))) = arrow
  exact (congrArg (transport (D := Global) (whole_round covers cof source target a) (whole_round covers cof source target b))
    (OverlapHom.assembles covers _)).trans (transport_inverse (D := Global) _ _ arrow)

theorem restrict_reassemble :
    (reassemble covers cof source target).comp (restrict covers cof source target) = Nerve.identity Local := by
  refine functor_ext (funext (piece_round covers cof source target)) ?_
  intro a b arrow
  apply OverlapHom.assemble_injective covers
  let moved := (restrict covers cof source target).map ((reassemble covers cof source target).map arrow)
  let forward : Functor Local Global := reassemble covers cof source target
  refine (map_transport forward (piece_round covers cof source target a) (piece_round covers cof source target b) moved).trans ?_
  change transport (D := Global) (whole_round covers cof source target (Realize a))
    (whole_round covers cof source target (Realize b))
    (OverlapHom.assemble covers (OverlapHom.restrict covers (transport (D := Global)
      (whole_round covers cof source target (Realize a)).symm
      (whole_round covers cof source target (Realize b)).symm (OverlapHom.assemble covers arrow)))) =
      OverlapHom.assemble covers arrow
  exact (congrArg (transport (D := Global) (whole_round covers cof source target (Realize a))
    (whole_round covers cof source target (Realize b))) (OverlapHom.assembles covers _)).trans
      (transport_inverse (D := Global) _ _ _)

section Simplices

variable {d e : Nat}

/-- Restriction and gluing apply to full coherent strings of strict
    refinements, including the arrow assigned to every ordered pair. -/
noncomputable def restrictSimplex (simplex : Nerve.Simplex Global d) : Nerve.Simplex Local d :=
  Nerve.map (restrict covers cof source target) simplex

noncomputable def assembleSimplex (simplex : Nerve.Simplex Local d) : Nerve.Simplex Global d :=
  Nerve.map (reassemble covers cof source target) simplex

theorem assemble_restrict_simplex (simplex : Nerve.Simplex Global d) :
    assembleSimplex covers cof source target (restrictSimplex covers cof source target simplex) = simplex :=
  congrArg (Functor.comp simplex) (reassemble_restrict (sortEq := sortEq) covers cof source target)

theorem restrict_assemble_simplex (simplex : Nerve.Simplex Local d) :
    restrictSimplex covers cof source target (assembleSimplex covers cof source target simplex) = simplex :=
  congrArg (Functor.comp simplex) (restrict_reassemble (sortEq := sortEq) covers cof source target)

theorem restrictSimplex_natural (simplex : Nerve.Simplex Global d) (shape : Nerve.OrdinalMap e d) :
    restrictSimplex covers cof source target (Nerve.restrict simplex shape) =
      Nerve.restrict (restrictSimplex covers cof source target simplex) shape :=
  Nerve.map_restrict _ simplex shape

theorem assembleSimplex_natural (simplex : Nerve.Simplex Local d) (shape : Nerve.OrdinalMap e d) :
    assembleSimplex covers cof source target (Nerve.restrict simplex shape) =
      Nerve.restrict (assembleSimplex covers cof source target simplex) shape :=
  Nerve.map_restrict _ simplex shape

end Simplices

section Horizontal

variable {Z : Diagram.{m,m,m} J} (finish : Rows (C := C) header.signature Z)
  (functional : TargetEvaluation.Functional target)

set_option hygiene false in
local notation "Pair(" a "," b ")" => WholeRoof (sortEq := sortEq) covers cof a b

variable {a a' a'' : Whole} {b b' b'' : Pair(target,finish)}

noncomputable def composeMoves
    (first : WholeHom covers cof source target a a') (next : WholeHom covers cof target finish b b') :
    WholeHom covers cof source finish (composeRoofs covers functional a b) (composeRoofs covers functional a' b') :=
  Refinement.horizontal covers (left := first) (right := next) (functional := functional)

theorem composeMoves_id (a : Whole) (b : Pair(target,finish)) :
    composeMoves covers cof source target finish functional
      (Refinement.identity covers a.2) (Refinement.identity covers b.2) =
        Refinement.identity covers (composeRoofs covers functional a b).2 := by
  apply WholeHom.ext covers
  · exact DiagramMap.ext_components fun _ _ _ => Subtype.ext (Prod.ext rfl rfl)
  · intro op entry
    cases entry
    rfl

theorem composeMoves_comp
    (first : WholeHom covers cof source target a a') (more : WholeHom covers cof source target a' a'')
    (next : WholeHom covers cof target finish b b') (later : WholeHom covers cof target finish b' b'') :
    composeMoves covers cof source target finish functional (WholeHom.comp covers first more) (WholeHom.comp covers next later) =
      WholeHom.comp covers (composeMoves covers cof source target finish functional first next)
        (composeMoves covers cof source target finish functional more later) := by
  apply WholeHom.ext covers
  · exact DiagramMap.ext_components fun _ _ _ => Subtype.ext (Prod.ext rfl rfl)
  · intro op entry
    rfl

/-- Pullback composition sends paired refinement simplices to an
    actual simplex, keeping all row witnesses in the two triangles. -/
noncomputable def composeSimplex {d : Nat} (first : Nerve.Simplex Global d)
    (next : Nerve.Simplex (wholeCategory covers cof target finish sortEq) d) :
    Nerve.Simplex (wholeCategory covers cof source finish sortEq) d where
  obj vertex := composeRoofs covers functional (first.obj vertex) (next.obj vertex)
  map arrow := composeMoves covers cof source target finish functional (first.map arrow) (next.map arrow)
  map_id vertex := by
    change composeMoves covers cof source target finish functional (first.map ((Nerve.ordinal _).id vertex))
      (next.map ((Nerve.ordinal _).id vertex)) = _
    have left := first.map_id vertex
    have right := next.map_id vertex
    exact (congrArg (fun move => composeMoves covers cof source target finish functional move
        (next.map ((Nerve.ordinal _).id vertex))) left).trans
      ((congrArg (fun move => composeMoves covers cof source target finish functional
          (Refinement.identity covers (first.obj vertex).2) move) right).trans
        (composeMoves_id covers cof source target finish functional (first.obj vertex) (next.obj vertex)))
  map_comp across after := by
    have left := first.map_comp across after
    have right := next.map_comp across after
    exact (congrArg (fun move => composeMoves covers cof source target finish functional move
        (next.map ((Nerve.ordinal _).thenDo across after))) left).trans
      ((congrArg (fun move => composeMoves covers cof source target finish functional
          (WholeHom.comp covers (first.map across) (first.map after)) move) right).trans
        (composeMoves_comp covers cof source target finish functional (first.map across) (first.map after)
          (next.map across) (next.map after)))

theorem composeSimplex_natural {d e : Nat} (first : Nerve.Simplex Global d)
    (next : Nerve.Simplex (wholeCategory covers cof target finish sortEq) d) (shape : Nerve.OrdinalMap e d) :
    composeSimplex covers cof source target finish functional (Nerve.restrict first shape) (Nerve.restrict next shape) =
      Nerve.restrict (composeSimplex covers cof source target finish functional first next) shape :=
  rfl

end Horizontal

section Associativity

variable {Z W : Diagram.{m,m,m} J} (middle : Rows (C := C) header.signature Z)
  (finish : Rows (C := C) header.signature W)
  (firstFull : TargetEvaluation.Functional target) (nextFull : TargetEvaluation.Functional middle)

set_option hygiene false in
local notation "FirstCat" => wholeCategory covers cof source target sortEq
set_option hygiene false in
local notation "MiddleCat" => wholeCategory covers cof target middle sortEq
set_option hygiene false in
local notation "LastCat" => wholeCategory covers cof middle finish sortEq

variable {n : Nat} (first : Nerve.Simplex FirstCat n) (next : Nerve.Simplex MiddleCat n)
  (last : Nerve.Simplex LastCat n)

set_option hygiene false in
local notation "LeftBracket" =>
  composeSimplex covers cof source middle finish nextFull
    (composeSimplex covers cof source target middle firstFull first next) last
set_option hygiene false in
local notation "RightBracket" =>
  composeSimplex covers cof source target finish firstFull first
    (composeSimplex covers cof target middle finish nextFull next last)

/-- The nested pullback rebracketing extends to a natural
    transformation on every actual refinement simplex. -/
noncomputable def associator : Transformation LeftBracket RightBracket where
  component vertex := Refinement.rebracket covers (first.obj vertex).2 (next.obj vertex).2 (last.obj vertex).2
    firstFull nextFull
  natural arrow := by
    apply WholeHom.ext covers
    · exact DiagramMap.ext_components fun _ _ _ =>
        Subtype.ext (Prod.ext rfl (Subtype.ext (Prod.ext rfl rfl)))
    · intro op entry
      rfl

theorem associator_natural {d : Nat} (shape : Nerve.OrdinalMap d n) :
    associator covers cof source target middle finish firstFull nextFull
      (Nerve.restrict first shape) (Nerve.restrict next shape) (Nerve.restrict last shape) =
      Nerve.restrictTransformation (associator covers cof source target middle finish firstFull nextFull first next last) shape :=
  rfl

end Associativity

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves
