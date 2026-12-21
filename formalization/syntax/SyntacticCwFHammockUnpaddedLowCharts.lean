import SyntacticCwFHammockLowEndpointGeometry
import SyntacticCwFHammockTerminalPadSplicing
import SyntacticCwFHammockLowInsertionLayout
import CubicalSignatureSimplicialRealization

namespace SyntacticCwF.Hammock.LowCompression.UnpaddedCharts

open SyntacticCwF.Hammock
open SyntacticCwF.Hammock.LowCompression
open SyntacticCwF.Hammock.MovingEndpointLeg (OverMap)
open SyntacticCwF.Hammock.LowCompression.IdentitySeam (Short)
open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization
  (Functor Inverse)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.GuardedCarrierReflection
  (composeInverse)
open NatCubical.Glue.Sections.SignatureSimplicialRealization (Simplicial Realization)

universe u v w

variable {C : SortCategory.{u,u}} (M : Marking C) (unit : C.Obj)

def shortHead (k : Nat) : Fin (k+2) → Direction := fun i => ShortLayout.signs k 1 i.castSucc

def longHead (k : Nat) : Fin (k+3) → Direction := fun i => LongLayout.signs k 1 i.castSucc

private theorem shortSigned (k : Nat) : TerminalPadSplicing.paddedSigns (shortHead k) = ShortLayout.signs k 1 := by
  funext i
  refine Fin.lastCases ?_ (fun j => Fin.lastCases_castSucc j) i
  exact Fin.lastCases_last.trans
    (show ShortLayout.signs k 1 (Fin.last (k+2)) = .forward by
      cases h : ShortLayout.signs k 1 (Fin.last (k+2))
      · rfl
      · have impossible := (InsertionLayout.short_backward (Fin.last (k+2))).mp h
        have val : (Fin.last (k+2)).val = k+2 := rfl
        omega).symm

private theorem longSigned (k : Nat) : TerminalPadSplicing.paddedSigns (longHead k) = LongLayout.signs k 1 := by
  funext i
  refine Fin.lastCases ?_ (fun j => Fin.lastCases_castSucc j) i
  exact Fin.lastCases_last.trans
    (show LongLayout.signs k 1 (Fin.last (k+3)) = .forward by
      cases h : LongLayout.signs k 1 (Fin.last (k+3))
      · rfl
      · have impossible := (LongLayout.signs_backward (Fin.last (k+3))).mp h
        have val : (Fin.last (k+3)).val = k+3 := rfl
        omega).symm

variable {m : Nat} {sign next : Fin m → Direction} {X Y : C.Obj}

private def retag (same : sign = next) :
    Functor (FixedShapes.category M sign X Y) (FixedShapes.category M next X Y) := by
  cases same
  exact Nerve.identity _

private theorem retag_vertex (same : sign = next) (row : FixedShapes.Diagram M sign X Y) (i : Fin (m+1)) :
    ((retag M same).obj row).vertex i = row.vertex i := by
  cases same
  rfl

private theorem retag_move (same : sign = next) {first last : FixedShapes.Diagram M sign X Y}
    (move : FixedShapes.Move first last) (i : Fin (m+1)) :
    HEq (((retag M same).map move).value i) (move.value i) := by
  cases same
  rfl

private theorem retag_inverse (same : sign = next) :
    (retag M (X := X) (Y := Y) same).comp (retag M same.symm) = Nerve.identity _ := by
  cases same
  rfl

private def inverseOver {H K : SortCategory.{u,u}} {source : Functor H C} {target : Functor K C}
    (over : OverMap source target) (reverse : Functor K H)
    (retraction : reverse.comp over.functor = Nerve.identity K) : OverMap target source :=
  MovingEndpointTail.overFunctor reverse (by
    have preserved : over.functor.comp target = source := Functor.ext_pointwise over.endpoint over.reads
    calc
      reverse.comp source = reverse.comp (over.functor.comp target) := congrArg (Functor.comp reverse) preserved.symm
      _ = (reverse.comp over.functor).comp target := rfl
      _ = target := by rw [retraction]; rfl)

private def shortDraw (k : Nat) (X : C.Obj) :
    OverMap (EndpointGeometry.shortEndpoint M (k := k) (X := X) (Y := unit) (0 : Fin 2))
      (TerminalPadSplicing.penultimate M (shortHead k) X unit) where
  functor := (ShortLayout.toFixed M k 1 X unit).comp (retag M (shortSigned k).symm)
  endpoint row := by
    have pos : (Fin.last (k+2)).castSucc = ShortLayout.suffixVertex k 1 0 := by apply Fin.ext; rfl
    exact (retag_vertex M (shortSigned k).symm (ShortLayout.toDiagram row) _).trans
      ((congrArg (ShortLayout.toDiagram row).vertex pos).trans (ShortLayout.toDiagram_suffix row 0))
  reads {first next} move := by
    have pos : (Fin.last (k+2)).castSucc = ShortLayout.suffixVertex k 1 0 := by apply Fin.ext; rfl
    refine (retag_move M (shortSigned k).symm (ShortLayout.toMove move) _).trans ?_
    rw [pos]
    exact ShortLayout.toMove_suffix move 0

private def longDraw (k : Nat) (X : C.Obj) :
    OverMap (EndpointGeometry.rowEndpoint M (k := k) (X := X) (Y := unit) (0 : Fin 2))
      (TerminalPadSplicing.penultimate M (longHead k) X unit) where
  functor := (LongLayout.toFixed M k 1 X unit).comp (retag M (longSigned k).symm)
  endpoint row := by
    have pos : (Fin.last (k+3)).castSucc = (LongLayout.Vertex.suffix (k := k) (l := 1) 0).index := by apply Fin.ext; rfl
    exact (retag_vertex M (longSigned k).symm (LongLayout.draw row) _).trans
      ((congrArg (LongLayout.draw row).vertex pos).trans (LongLayout.draw_vertex row (.suffix 0)))
  reads {first next} move := by
    have pos : (Fin.last (k+3)).castSucc = (LongLayout.Vertex.suffix (k := k) (l := 1) 0).index := by apply Fin.ext; rfl
    refine (retag_move M (longSigned k).symm (LongLayout.drawMove move) _).trans ?_
    rw [pos]
    exact LongLayout.drawMove_at move (.suffix 0)

private def shortReverse (k : Nat) (X : C.Obj) :
    Functor (FixedShapes.category M (TerminalPadSplicing.paddedSigns (shortHead k)) X unit)
      (Short.category M k 1 X unit) :=
  (retag M (shortSigned k)).comp (ShortLayout.fromFixed M k 1 X unit)

private def longReverse (k : Nat) (X : C.Obj) :
    Functor (FixedShapes.category M (TerminalPadSplicing.paddedSigns (longHead k)) X unit)
      (Row.category M k 1 X unit) :=
  (retag M (longSigned k)).comp (LongLayout.fromFixed M k 1 X unit)

private theorem shortReverse_read (k : Nat) (X : C.Obj) :
    (shortReverse M unit k X).comp (shortDraw M unit k X).functor = Nerve.identity _ := by
  change ((retag M (shortSigned k)).comp (ShortLayout.fromFixed M k 1 X unit)).comp
    ((ShortLayout.toFixed M k 1 X unit).comp (retag M (shortSigned k).symm)) = _
  rw [show ((retag M (shortSigned k)).comp (ShortLayout.fromFixed M k 1 X unit)).comp
    ((ShortLayout.toFixed M k 1 X unit).comp (retag M (shortSigned k).symm)) =
      (retag M (shortSigned k)).comp (((ShortLayout.fromFixed M k 1 X unit).comp
        (ShortLayout.toFixed M k 1 X unit)).comp (retag M (shortSigned k).symm)) from rfl]
  rw [ShortLayout.fromFixed_toFixed]
  exact retag_inverse M _

private theorem shortDraw_read (k : Nat) (X : C.Obj) :
    (shortDraw M unit k X).functor.comp (shortReverse M unit k X) = Nerve.identity _ := by
  change (ShortLayout.toFixed M k 1 X unit).comp
    (((retag M (shortSigned k).symm).comp (retag M (shortSigned k))).comp
      (ShortLayout.fromFixed M k 1 X unit)) = _
  rw [retag_inverse]
  exact ShortLayout.toFixed_fromFixed M k 1 X unit

private theorem longReverse_read (k : Nat) (X : C.Obj) :
    (longReverse M unit k X).comp (longDraw M unit k X).functor = Nerve.identity _ := by
  change (retag M (longSigned k)).comp (((LongLayout.fromFixed M k 1 X unit).comp
    (LongLayout.toFixed M k 1 X unit)).comp (retag M (longSigned k).symm)) = _
  rw [LongLayout.fromFixed_toFixed]
  exact retag_inverse M _

private theorem longDraw_read (k : Nat) (X : C.Obj) :
    (longDraw M unit k X).functor.comp (longReverse M unit k X) = Nerve.identity _ := by
  change (LongLayout.toFixed M k 1 X unit).comp
    (((retag M (longSigned k).symm).comp (retag M (longSigned k))).comp
      (LongLayout.fromFixed M k 1 X unit)) = _
  rw [retag_inverse]
  exact LongLayout.toFixed_fromFixed M k 1 X unit

variable (terminalName : ∀ A : C.Obj, C.Hom A unit)
variable (terminalUnique : ∀ {A : C.Obj} (first next : C.Hom A unit), first = next)

variable {n : Nat} (k : Nat) (X Z : C.Obj) (signs : Fin n → Direction)

private abbrev start := FixedShapeTail.start M signs Z

private def shortRead :=
  MovingEndpointTail.extend (start M Z signs) (inverseOver (shortDraw M unit k X) (shortReverse M unit k X) (shortReverse_read M unit k X))

private def longRead :=
  MovingEndpointTail.extend (start M Z signs) (inverseOver (longDraw M unit k X) (longReverse M unit k X) (longReverse_read M unit k X))

private def chartShort :=
  MovingEndpointTail.extend (start M Z signs) (shortDraw M unit k X)

private def chartLong :=
  MovingEndpointTail.extend (start M Z signs) (longDraw M unit k X)

/-- The normalized insertion on the original numbered diagrams. The
    one forward terminal padding edge has been eliminated at both ends.
    All signs of the continuation are the supplied original signs. -/
def insertion :
    Functor (FixedShapes.category M (TerminalPadSplicing.signs (shortHead k) signs) X Z)
      (FixedShapes.category M (TerminalPadSplicing.signs (longHead k) signs) X Z) :=
  let split := TerminalPadSplicing.split M (shortHead k) signs X Z unit terminalName terminalUnique
  let old := MovingEndpointTail.extend (start M Z signs)
    (EndpointGeometry.insertion M (k := k) (X := X) (Y := unit) (0 : Fin 2))
  let splice := TerminalPadSplicing.splice M (longHead k) signs X Z unit
  ((((split.comp (shortRead M unit k X Z signs)).comp old).comp (chartLong M unit k X Z signs)).comp splice)

variable {T : SortCategory.{v,w}} (eval : Realization.{u,v,w} T)

private def realizedOfStrictInverse {A B : SortCategory.{u,u}} (forward : Functor A B) (reverse : Functor B A)
    (first : forward.comp reverse = Nerve.identity A) (next : reverse.comp forward = Nerve.identity B) :
    Inverse (eval.nerveFunctor.map forward) :=
  let r := eval.nerveFunctor
  ⟨r.map reverse,
    (r.map_comp forward reverse).symm.trans ((congrArg r.map first).trans (r.map_id _)),
    (r.map_comp reverse forward).symm.trans ((congrArg r.map next).trans (r.map_id _))⟩

private def realizedChain {A B C : SortCategory.{u,u}} {first : Functor A B} {next : Functor B C}
    (a : Inverse (eval.nerveFunctor.map first))
    (b : Inverse (eval.nerveFunctor.map next)) :
    Inverse (eval.nerveFunctor.map (first.comp next)) := by
  change Inverse (eval.nerveFunctor.map
    (({ Obj := SortCategory, Hom := Functor, id := Nerve.identity, thenDo := Functor.comp,
        id_then := fun _ => rfl, then_id := fun _ => rfl, assoc := fun _ _ _ => rfl } :
      SortCategory.{u+1,u}).thenDo first next))
  rw [eval.nerveFunctor.map_comp]
  exact composeInverse a b

/-- Actual native invariance of the normalized positive
    comparison on the unpadded fixed-width charts, with any signed tail. -/
noncomputable def realizedInverse
    (middle : Inverse (eval.functor.map (Simplicial.nerveMap
      (MovingEndpointTail.extend (start M Z signs)
        (EndpointGeometry.insertion M (k := k) (X := X) (Y := unit) (0 : Fin 2)))))) :
    Inverse (eval.functor.map (Simplicial.nerveMap (insertion M unit terminalName terminalUnique k X Z signs))) := by
  let split := TerminalPadSplicing.split M (shortHead k) signs X Z unit terminalName terminalUnique
  let splice := TerminalPadSplicing.splice M (longHead k) signs X Z unit
  have splitInv : Inverse (eval.nerveFunctor.map split) :=
    realizedOfStrictInverse eval split (TerminalPadSplicing.splice M (shortHead k) signs X Z unit)
      (TerminalPadSplicing.split_splice M (shortHead k) signs X Z unit terminalName terminalUnique)
      (TerminalPadSplicing.splice_split M (shortHead k) signs X Z unit terminalName terminalUnique)
  have spliceInv : Inverse (eval.nerveFunctor.map splice) :=
    realizedOfStrictInverse eval splice (TerminalPadSplicing.split M (longHead k) signs X Z unit terminalName terminalUnique)
      (TerminalPadSplicing.splice_split M (longHead k) signs X Z unit terminalName terminalUnique)
      (TerminalPadSplicing.split_splice M (longHead k) signs X Z unit terminalName terminalUnique)
  have shortInv : Inverse (eval.nerveFunctor.map (shortRead M unit k X Z signs)) :=
    realizedOfStrictInverse eval (shortRead M unit k X Z signs) (chartShort M unit k X Z signs)
      (MovingEndpointTail.extend_inverse (start M Z signs) _ _ (shortReverse_read M unit k X))
      (MovingEndpointTail.extend_inverse (start M Z signs) _ _ (shortDraw_read M unit k X))
  have longInv : Inverse (eval.nerveFunctor.map (chartLong M unit k X Z signs)) :=
    realizedOfStrictInverse eval (chartLong M unit k X Z signs) (longRead M unit k X Z signs)
      (MovingEndpointTail.extend_inverse (start M Z signs) _ _ (longDraw_read M unit k X))
      (MovingEndpointTail.extend_inverse (start M Z signs) _ _ (longReverse_read M unit k X))
  exact realizedChain eval (realizedChain eval (realizedChain eval (realizedChain eval splitInv shortInv) middle) longInv) spliceInv

private theorem retag_edge (same : sign = next) (row : FixedShapes.Diagram M sign X Y) (i : Fin m) :
    HEq (((retag M same).obj row).edge i) (row.edge i) := by
  cases same
  rfl

private theorem diagram_edge_heq {a b : FixedShapes.Diagram M sign X Y} (same : a = b) (i : Fin m) :
    HEq (a.edge i) (b.edge i) := by
  cases same
  rfl

private def paddedInsertion (k : Nat) (X : C.Obj) :
    Functor (FixedShapes.category M (TerminalPadSplicing.paddedSigns (shortHead k)) X unit)
      (FixedShapes.category M (TerminalPadSplicing.paddedSigns (longHead k)) X unit) :=
  ((retag M (shortSigned k)).comp (PositiveInsertion.insertion InsertionLayout.short_backward)).comp (retag M (longSigned k).symm)

private def joinedInsertion (k : Nat) (X : C.Obj) :
    OverMap (TerminalPadSplicing.penultimate M (shortHead k) X unit)
      (TerminalPadSplicing.penultimate M (longHead k) X unit) :=
  MovingEndpointTail.thenOver (inverseOver (shortDraw M unit k X) (shortReverse M unit k X) (shortReverse_read M unit k X))
    (MovingEndpointTail.thenOver (EndpointGeometry.insertion M (k := k) (X := X) (Y := unit) (0 : Fin 2))
      (longDraw M unit k X))

private theorem joined_padded (k : Nat) (X : C.Obj) :
    (joinedInsertion M unit k X).functor = paddedInsertion M unit k X := by
  change (retag M (shortSigned k)).comp ((ShortLayout.fromFixed M k 1 X unit).comp
    (((Short.insertion M k 1 X unit).comp (LongLayout.toFixed M k 1 X unit)).comp
      (retag M (longSigned k).symm))) = _
  rw [← InsertionLayout.insertion_commutes]
  change (retag M (shortSigned k)).comp (((ShortLayout.fromFixed M k 1 X unit).comp
    (ShortLayout.toFixed M k 1 X unit)).comp ((PositiveInsertion.insertion InsertionLayout.short_backward).comp
      (retag M (longSigned k).symm))) = _
  rw [ShortLayout.fromFixed_toFixed]
  rfl

private theorem insertion_rechart :
    insertion M unit terminalName terminalUnique k X Z signs =
      ((TerminalPadSplicing.split M (shortHead k) signs X Z unit terminalName terminalUnique).comp
        (MovingEndpointTail.extend (start M Z signs) (joinedInsertion M unit k X))).comp
      (TerminalPadSplicing.splice M (longHead k) signs X Z unit) := rfl

private abbrev ShortFull := FixedShapes.Diagram M (TerminalPadSplicing.signs (shortHead k) signs) X Z
private abbrev LongFull := FixedShapes.Diagram M (TerminalPadSplicing.signs (longHead k) signs) X Z

private def splitRow (row : ShortFull M k X Z signs) :=
  (TerminalPadSplicing.split M (shortHead k) signs X Z unit terminalName terminalUnique).obj row

private def joinedRow (row : ShortFull M k X Z signs) :=
  (MovingEndpointTail.extend (start M Z signs) (joinedInsertion M unit k X)).obj (splitRow M unit terminalName terminalUnique k X Z signs row)

private theorem joinedRow_old (row : ShortFull M k X Z signs) :
    (joinedRow M unit terminalName terminalUnique k X Z signs row).old = (paddedInsertion M unit k X).obj (splitRow M unit terminalName terminalUnique k X Z signs row).old :=
  congrArg (fun F => F.obj (splitRow M unit terminalName terminalUnique k X Z signs row).old) (joined_padded M unit k X)

private theorem oldVertex_left (k : Nat) (i : Fin (k+3)) :
    PositiveInsertion.oldVertex k 1 i.castSucc.castSucc = i.castSucc := by
  apply Fin.ext
  have before : i.val ≤ k+2 := by have bound := i.isLt; omega
  simp [PositiveInsertion.oldVertex, before]

private theorem oldEdge_left (k : Nat) (i : Fin (k+2)) :
    PositiveInsertion.oldEdge k 1 i.castSucc.castSucc (by have bound := i.isLt; simp only [Fin.val_castSucc]; omega) =
      i.castSucc := by
  apply Fin.ext
  have before : i.val < k+2 := i.isLt
  simp [PositiveInsertion.oldEdge, before]

private theorem paddedVertex_left (row : TerminalPadSplicing.Lead M (shortHead k) X unit) (i : Fin (k+3)) :
    ((paddedInsertion M unit k X).obj row).vertex i.castSucc.castSucc = row.vertex i.castSucc := by
  let short := (retag M (shortSigned k)).obj row
  let inserted := PositiveInsertion.insert InsertionLayout.short_backward short
  exact (retag_vertex M (longSigned k).symm inserted _).trans
    ((congrArg short.vertex (oldVertex_left k i)).trans (retag_vertex M (shortSigned k) row _))

private theorem paddedEdge_left (row : TerminalPadSplicing.Lead M (shortHead k) X unit) (i : Fin (k+2)) :
    HEq (((paddedInsertion M unit k X).obj row).edge i.castSucc.castSucc) (row.edge i.castSucc) := by
  let short := (retag M (shortSigned k)).obj row
  let inserted := PositiveInsertion.insert InsertionLayout.short_backward short
  have kept := PositiveInsertion.retained_edge InsertionLayout.short_backward short i.castSucc.castSucc
    (by have bound := i.isLt; simp only [Fin.val_castSucc]; omega)
  rw [oldEdge_left] at kept
  exact (retag_edge M X (longSigned k).symm inserted _).trans (kept.trans (retag_edge M X (shortSigned k) row _))

private theorem identity_heq {A B : C.Obj} (same : A = B) :
    HEq (Edge.identity M .backward A) (Edge.identity M .backward B) := by
  cases same
  rfl

private theorem paddedEdge_seam (row : TerminalPadSplicing.Lead M (shortHead k) X unit) :
    HEq (((paddedInsertion M unit k X).obj row).edge (Fin.last (k+2)).castSucc)
      (Edge.identity M .backward (row.vertex (Fin.last (k+2)).castSucc)) := by
  let short := (retag M (shortSigned k)).obj row
  let inserted := PositiveInsertion.insert InsertionLayout.short_backward short
  let i := (Fin.last (k+2)).castSucc
  have seam := PositiveInsertion.seam_edge InsertionLayout.short_backward short i rfl
  have pos : PositiveInsertion.oldVertex k 1 i.castSucc = (Fin.last (k+2)).castSucc :=
    oldVertex_left k (Fin.last (k+2))
  exact (retag_edge M X (longSigned k).symm inserted _).trans
    (seam.trans (identity_heq M ((congrArg short.vertex pos).trans (retag_vertex M (shortSigned k) row _))))

/-- The original prefix coordinates, up to and including the moving
    junction, remain exactly the original vertices. -/
theorem vertex_left (row : ShortFull M k X Z signs) (i : Fin (k+3)) :
    ((insertion M unit terminalName terminalUnique k X Z signs).obj row).vertex (TerminalPadSplicing.leadV (n := n) (p := k+2) i.castSucc) =
      row.vertex (TerminalPadSplicing.leadV (n := n) (p := k+1) i) := by
  rw [insertion_rechart]
  refine (TerminalPadSplicing.splice_left M (longHead k) signs X Z unit (joinedRow M unit terminalName terminalUnique k X Z signs row) i.castSucc).trans ?_
  exact (congrArg (fun chart => chart.vertex i.castSucc.castSucc) (joinedRow_old M unit terminalName terminalUnique k X Z signs row)).trans
    ((paddedVertex_left M unit k X (splitRow M unit terminalName terminalUnique k X Z signs row).old i).trans
      (TerminalPadSplicing.leadVertex_old M (shortHead k) signs X Z unit row i))

/-- Every vertex of the original full tail, including the newly
    duplicated junction, retains its exact original value. -/
theorem vertex_right (row : ShortFull M k X Z signs) (i : Fin (n+1)) :
    ((insertion M unit terminalName terminalUnique k X Z signs).obj row).vertex (TerminalPadSplicing.tailV (p := k+2) i) =
      row.vertex (TerminalPadSplicing.tailV (p := k+1) i) := by
  rw [insertion_rechart]
  exact TerminalPadSplicing.splice_right M (longHead k) signs X Z unit (joinedRow M unit terminalName terminalUnique k X Z signs row) i

/-- Retained prefix edges read the original actual edges. -/
theorem edge_left (row : ShortFull M k X Z signs) (i : Fin (k+2)) :
    HEq (((insertion M unit terminalName terminalUnique k X Z signs).obj row).edge (i.castSucc.castAdd n)) (row.edge (i.castAdd n)) := by
  rw [insertion_rechart]
  have same := joinedRow_old M unit terminalName terminalUnique k X Z signs row
  have edgeEq := diagram_edge_heq M X same i.castSucc.castSucc
  exact (TerminalPadSplicing.splice_left_edge M (longHead k) signs X Z unit (joinedRow M unit terminalName terminalUnique k X Z signs row) i.castSucc).trans
    (edgeEq.trans ((paddedEdge_left M unit k X (splitRow M unit terminalName terminalUnique k X Z signs row).old i).trans
      (TerminalPadSplicing.splitLead_edge M (shortHead k) signs X Z unit terminalName row i)))

/-- Every continuation edge reads its original value after shifting
    by the single inserted column. -/
theorem edge_right (row : ShortFull M k X Z signs) (i : Fin n) :
    HEq (((insertion M unit terminalName terminalUnique k X Z signs).obj row).edge (i.natAdd (k+3))) (row.edge (i.natAdd (k+2))) := by
  rw [insertion_rechart]
  exact (TerminalPadSplicing.splice_right_edge M (longHead k) signs X Z unit
    (joinedRow M unit terminalName terminalUnique k X Z signs row) i).trans
    (TerminalPadSplicing.splitTail_edge M (shortHead k) signs X Z row i)

/-- The new seam is the literal marked identity at the original junction. -/
theorem edge_seam (row : ShortFull M k X Z signs) :
    HEq (((insertion M unit terminalName terminalUnique k X Z signs).obj row).edge ((Fin.last (k+2)).castAdd n))
      (Edge.identity M .backward (row.vertex (TerminalPadSplicing.leadV (n := n) (p := k+1) (Fin.last (k+2))))) := by
  rw [insertion_rechart]
  have same := joinedRow_old M unit terminalName terminalUnique k X Z signs row
  have edgeEq := diagram_edge_heq M X same (Fin.last (k+2)).castSucc
  exact (TerminalPadSplicing.splice_left_edge M (longHead k) signs X Z unit
    (joinedRow M unit terminalName terminalUnique k X Z signs row) (Fin.last (k+2))).trans
    (edgeEq.trans ((paddedEdge_seam M unit k X (splitRow M unit terminalName terminalUnique k X Z signs row).old).trans
      (identity_heq M (TerminalPadSplicing.leadVertex_old M (shortHead k) signs X Z unit row (Fin.last (k+2))))))

theorem direction_left (i : Fin (k+2)) :
    TerminalPadSplicing.signs (longHead k) signs (i.castSucc.castAdd n) =
      TerminalPadSplicing.signs (shortHead k) signs (i.castAdd n) := by
  unfold TerminalPadSplicing.signs
  rw [Fin.addCases_left, Fin.addCases_left]
  change LongLayout.signs k 1 i.castSucc.castSucc = ShortLayout.signs k 1 i.castSucc
  have equivalence : LongLayout.signs k 1 i.castSucc.castSucc = .backward ↔ ShortLayout.signs k 1 i.castSucc = .backward := by
    rw [LongLayout.signs_backward, InsertionLayout.short_backward]
    simp only [Fin.val_castSucc]
    have below := i.isLt
    omega
  cases a : LongLayout.signs k 1 i.castSucc.castSucc <;>
    cases b : ShortLayout.signs k 1 i.castSucc <;> simp_all

theorem direction_right (i : Fin n) :
    TerminalPadSplicing.signs (longHead k) signs (i.natAdd (k+3)) =
      TerminalPadSplicing.signs (shortHead k) signs (i.natAdd (k+2)) := by
  simp only [TerminalPadSplicing.signs, Fin.addCases_right]

theorem direction_seam :
    TerminalPadSplicing.signs (longHead k) signs ((Fin.last (k+2)).castAdd n) = .backward := by
  unfold TerminalPadSplicing.signs
  rw [Fin.addCases_left]
  exact (LongLayout.signs_backward _).mpr (Or.inr rfl)

private theorem diagram_move_heq {A : SortCategory.{u,u}}
    {first next : Functor A (FixedShapes.category M sign X Y)} (same : first = next)
    {a b : A.Obj} (move : A.Hom a b) (i : Fin (m+1)) :
    HEq ((first.map move).value i) ((next.map move).value i) := by
  cases same
  rfl

private theorem paddedMove_left {first next : TerminalPadSplicing.Lead M (shortHead k) X unit}
    (move : FixedShapes.Move first next) (i : Fin (k+3)) :
    HEq (((paddedInsertion M unit k X).map move).value i.castSucc.castSucc) (move.value i.castSucc) := by
  let short := (retag M (shortSigned k)).map move
  let inserted := PositiveInsertion.insertMove InsertionLayout.short_backward short
  exact (retag_move M (longSigned k).symm inserted _).trans
    ((show HEq (short.value (PositiveInsertion.oldVertex k 1 i.castSucc.castSucc)) (short.value i.castSucc) by
      rw [oldVertex_left]).trans (retag_move M (shortSigned k) move _))

/-- The old vertical components retain their exact numbered prefix
    positions on every original marked ladder. -/
theorem move_left {first next : ShortFull M k X Z signs} (move : FixedShapes.Move first next) (i : Fin (k+3)) :
    HEq (((insertion M unit terminalName terminalUnique k X Z signs).map move).value (TerminalPadSplicing.leadV (n := n) (p := k+2) i.castSucc))
      (move.value (TerminalPadSplicing.leadV (n := n) (p := k+1) i)) := by
  rw [insertion_rechart]
  let headMove := (TerminalPadSplicing.split M (shortHead k) signs X Z unit terminalName terminalUnique).map move
  let joined := (MovingEndpointTail.extend (start M Z signs) (joinedInsertion M unit k X)).map headMove
  exact (TerminalPadSplicing.spliceValue_left M (longHead k) signs X Z unit joined i.castSucc).trans
    ((diagram_move_heq M X (joined_padded M unit k X) headMove.old i.castSucc.castSucc).trans
      ((paddedMove_left M unit k X headMove.old i).trans
        (TerminalPadSplicing.leadMove_old M (shortHead k) signs X Z unit move i)))

/-- The actual continuation ladder survives with every original
    marked arrow, including the common moving endpoint. -/
theorem move_right {first next : ShortFull M k X Z signs} (move : FixedShapes.Move first next) (i : Fin (n+1)) :
    HEq (((insertion M unit terminalName terminalUnique k X Z signs).map move).value (TerminalPadSplicing.tailV (p := k+2) i))
      (move.value (TerminalPadSplicing.tailV (p := k+1) i)) := by
  rw [insertion_rechart]
  let joined := ((TerminalPadSplicing.split M (shortHead k) signs X Z unit terminalName terminalUnique).comp
    (MovingEndpointTail.extend (start M Z signs) (joinedInsertion M unit k X))).map move
  exact TerminalPadSplicing.spliceValue_right M (longHead k) signs X Z unit joined i

end SyntacticCwF.Hammock.LowCompression.UnpaddedCharts
