import CubicalSignatureAdaptiveRoofCoherence

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves

open Signature LedgerIteration ConstructorCharts ScheduledTarget
open RawPrefixRecovery.Models (Rows Full)
open DeclarativeRaw.Named (Names)
open RoofLocalization (Transformation)

universe m u v

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token Root Label : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  {table : Table SortLabel VarLabel Token Root Label} {header : Table.Checked sorts table}
  {body : Body (J := J) table} {I : Type m} {parts : I → Prefix (C := C) header body}
  (covers : Cover header body parts) (cof : Cofibrations) {A B K : Diagram.{m,m,m} J}
  (a : Rows (C := C) header.signature A) (b : Rows (C := C) header.signature B)
  (c : Rows (C := C) header.signature K)
  (complete : Full (stage (sortEq := sortEq) covers).written b)

set_option hygiene false in
local notation "Roofs(" first "," last ")" => WholeRoof (sortEq := sortEq) covers cof first last
set_option hygiene false in
local notation "Func" => complete.1.functional

private noncomputable def unit : Roofs(b,b) :=
  ⟨_, Roof.identity complete cof⟩

set_option hygiene false in
local notation "Unit" => unit covers cof b complete
set_option hygiene false in
local notation "Pair(" fst "," snd ")" => composeRoofs covers (Func) fst snd
set_option hygiene false in
local notation "Triple(" fst "," snd ")" => Pair(fst,Pair((Unit),snd))

section Projection

variable (ab : Roofs(a,b)) (bc : Roofs(b,c))

/-- Collapse the two unit insertions by projecting away the duplicate
    middle rows, with no change to either actual outer leg witness. -/
noncomputable def forgetUnit : WholeHom covers cof a c (Triple(ab,bc)) (Pair(ab,bc)) := by
  let inner := Pair((Unit),bc)
  let first := DiagramPullback.left ab.1.right inner.1.left
  let rest := DiagramPullback.right ab.1.right inner.1.left
  let last := composeMap rest (DiagramPullback.right (Unit).1.right bc.1.left)
  have compatible : composeMap first ab.1.right = composeMap last bc.1.left := by
    apply DiagramMap.ext_components
    intro i d point
    exact point.property.symm.trans point.val.2.property.symm
  let firstRows := DemandInterpretation.Pullback.leftRows ab.2.right inner.2.left (Func)
  let restRows := DemandInterpretation.Pullback.rightRows ab.2.right inner.2.left (Func)
  let lastRows := composeRows restRows (DemandInterpretation.Pullback.rightRows (Unit).2.right bc.2.left (Func))
  exact {
    value := DiagramPullback.lift ab.1.right bc.1.left first last compatible
    carries := DemandInterpretation.Pullback.liftRows ab.2.right bc.2.left (Func) firstRows lastRows compatible
    left := rfl
    right := rfl
    leftRows _ _ := rfl
    rightRows _ _ := rfl }

theorem forgetUnit_rows (op : header.signature.Operation) (row : (Triple(ab,bc)).2.rows.Row op) :
    let image := (forgetUnit covers cof a b c complete ab bc).carries.row (op := op) row
    image.left = row.left ∧ image.right = row.right.right :=
  ⟨rfl, rfl⟩

theorem rightUnit_forget :
    WholeHom.comp covers (triangleViaRight covers cof a b c complete ab bc)
      (forgetUnit covers cof a b c complete ab bc) = Refinement.identity covers (Pair(ab,bc)).2 := by
  apply WholeHom.ext covers
  · exact DiagramMap.ext_components fun _ _ _ => Subtype.ext (Prod.ext rfl rfl)
  · intro op row
    cases row
    rfl

theorem leftUnit_forget :
    WholeHom.comp covers (triangleViaLeft covers cof a b c complete ab bc)
      (forgetUnit covers cof a b c complete ab bc) = Refinement.identity covers (Pair(ab,bc)).2 := by
  apply WholeHom.ext covers
  · exact DiagramMap.ext_components fun _ _ _ => Subtype.ext (Prod.ext rfl rfl)
  · intro op row
    cases row
    rfl

/-- Equalizing the chosen triangle is unconditional on the strict
    middle-row image, including when the original witness rows differ. -/
theorem unit_triangle_image :
    WholeHom.comp covers (triangleViaRight covers cof a b c complete ab bc) (forgetUnit covers cof a b c complete ab bc) =
      WholeHom.comp covers (triangleViaLeft covers cof a b c complete ab bc) (forgetUnit covers cof a b c complete ab bc) :=
  (rightUnit_forget covers cof a b c complete ab bc).trans (leftUnit_forget covers cof a b c complete ab bc).symm

end Projection

section NaturalProjection

variable {ab ab' : Roofs(a,b)} {bc bc' : Roofs(b,c)}
  (first : WholeHom covers cof a b ab ab') (next : WholeHom covers cof b c bc bc')

noncomputable def insertUnitMove :
    WholeHom covers cof a c (Triple(ab,bc)) (Triple(ab',bc')) :=
  composeMoves covers cof a b c (Func) (a := ab) (a' := ab')
    (b := Pair((Unit),bc)) (b' := Pair((Unit),bc')) first
      (composeMoves covers cof b b c (Func) (a := Unit) (a' := Unit) (b := bc) (b' := bc')
        (Refinement.identity covers (Unit).2) next)

theorem forgetUnit_natural :
    WholeHom.comp covers (insertUnitMove covers cof a b c complete first next)
      (forgetUnit covers cof a b c complete ab' bc') =
      WholeHom.comp covers (forgetUnit covers cof a b c complete ab bc)
        (composeMoves covers cof a b c (Func) (a := ab) (a' := ab') (b := bc) (b' := bc') first next) := by
  apply WholeHom.ext covers
  · exact DiagramMap.ext_components fun _ _ _ => Subtype.ext (Prod.ext rfl rfl)
  · intro op row
    rfl

end NaturalProjection

section Simplices

set_option hygiene false in
local notation "RoofCat(" fst "," snd ")" => wholeCategory covers cof fst snd sortEq

private noncomputable def unitSimplex (n : Nat) : Nerve.Simplex (RoofCat(b,b)) n where
  obj _ := Unit
  map _ := Refinement.identity covers (Unit).2
  map_id _ := rfl
  map_comp _ _ := rfl

variable {n : Nat} (first : Nerve.Simplex (RoofCat(a,b)) n) (next : Nerve.Simplex (RoofCat(b,c)) n)

set_option hygiene false in
local notation "WithoutUnit" => composeSimplex covers cof a b c (Func) first next
set_option hygiene false in
local notation "WithUnit" => composeSimplex covers cof a b c (Func) first
  (composeSimplex covers cof b b c (Func) (unitSimplex covers cof b complete n) next)

/-- Drop the middle unit along every actual refinement simplex. -/
noncomputable def forgetUnitSimplex : Transformation WithUnit WithoutUnit where
  component vertex := forgetUnit covers cof a b c complete (first.obj vertex) (next.obj vertex)
  natural arrow := forgetUnit_natural covers cof a b c complete (first.map arrow) (next.map arrow)

theorem forgetUnitSimplex_natural {d : Nat} (shape : Nerve.OrdinalMap d n) :
    forgetUnitSimplex covers cof a b c complete (Nerve.restrict first shape) (Nerve.restrict next shape) =
      Nerve.restrictTransformation (forgetUnitSimplex covers cof a b c complete first next) shape :=
  rfl

end Simplices

namespace Nerve

/-- Edge paths in the nerve have oriented refinements and their formal
    reversals. Their two endpoints are retained in the type. -/
inductive EdgePath (D : SortCategory.{u,v}) : D.Obj → D.Obj → Type (max u v) where
  | constant (a : D.Obj) : EdgePath D a a
  | edge {a b : D.Obj} (arrow : D.Hom a b) : EdgePath D a b
  | backward {a b : D.Obj} (arrow : D.Hom a b) : EdgePath D b a
  | thenPath {a b c : D.Obj} (first : EdgePath D a b) (next : EdgePath D b c) : EdgePath D a c

/-- Relative edge-path homotopy uses degenerate edges, the triangles
    of composable refinements, and cancellation of edge reversals. -/
inductive EdgeHomotopy {D : SortCategory.{u,v}} :
    {a b : D.Obj} → EdgePath D a b → EdgePath D a b → Prop where
  | identity (a : D.Obj) : EdgeHomotopy (.edge (D.id a)) (.constant a)
  | triangle {a b c : D.Obj} (first : D.Hom a b) (next : D.Hom b c) :
      EdgeHomotopy (.thenPath (.edge first) (.edge next)) (.edge (D.thenDo first next))
  | cancel {a b : D.Obj} (edge : D.Hom a b) :
      EdgeHomotopy (.thenPath (.edge edge) (.backward edge)) (.constant a)
  | cancelBackward {a b : D.Obj} (edge : D.Hom a b) :
      EdgeHomotopy (.thenPath (.backward edge) (.edge edge)) (.constant b)
  | refl {a b : D.Obj} (path : EdgePath D a b) : EdgeHomotopy path path
  | before {a b c : D.Obj} (first : EdgePath D a b) {p q : EdgePath D b c} :
      EdgeHomotopy p q → EdgeHomotopy (.thenPath first p) (.thenPath first q)
  | after {a b c : D.Obj} {p q : EdgePath D a b} (next : EdgePath D b c) :
      EdgeHomotopy p q → EdgeHomotopy (.thenPath p next) (.thenPath q next)
  | leftUnit {a b : D.Obj} (p : EdgePath D a b) : EdgeHomotopy (.thenPath (.constant a) p) p
  | rightUnit {a b : D.Obj} (p : EdgePath D a b) : EdgeHomotopy (.thenPath p (.constant b)) p
  | assoc {a b c d : D.Obj} (p : EdgePath D a b) (q : EdgePath D b c) (r : EdgePath D c d) :
      EdgeHomotopy (.thenPath p (.thenPath q r)) (.thenPath (.thenPath p q) r)
  | symm {a b : D.Obj} {p q : EdgePath D a b} : EdgeHomotopy p q → EdgeHomotopy q p
  | trans {a b : D.Obj} {p q r : EdgePath D a b} : EdgeHomotopy p q → EdgeHomotopy q r → EdgeHomotopy p r

theorem splitting_homotopy {D : SortCategory.{u,v}} {a b : D.Obj}
    (sectionMap : D.Hom a b) (projection : D.Hom b a) (splits : D.thenDo sectionMap projection = D.id a) :
    EdgeHomotopy (EdgePath.edge sectionMap) (EdgePath.backward projection) := by
  have cancels := EdgeHomotopy.before (EdgePath.edge sectionMap) (EdgeHomotopy.cancel projection)
  have composed := EdgeHomotopy.after (EdgePath.backward projection) (EdgeHomotopy.triangle sectionMap projection)
  rw [splits] at composed
  exact (EdgeHomotopy.rightUnit (EdgePath.edge sectionMap)).symm.trans
    (cancels.symm.trans ((EdgeHomotopy.assoc (EdgePath.edge sectionMap) (EdgePath.edge projection)
      (EdgePath.backward projection)).trans (composed.trans
      ((EdgeHomotopy.after (EdgePath.backward projection) (EdgeHomotopy.identity a)).trans
        (EdgeHomotopy.leftUnit (EdgePath.backward projection))))))

end Nerve

section Relative

variable (ab : Roofs(a,b)) (bc : Roofs(b,c))

/-- The unit comparison arrows are homotopic relative to their fixed
    endpoints in the edge-path homotopy relation of the strict refinement nerve. -/
theorem unit_triangle_edge_homotopy :
    Nerve.EdgeHomotopy
      (Nerve.EdgePath.edge (D := wholeCategory covers cof a c sortEq) (triangleViaRight covers cof a b c complete ab bc))
      (Nerve.EdgePath.edge (D := wholeCategory covers cof a c sortEq) (triangleViaLeft covers cof a b c complete ab bc)) :=
  (Nerve.splitting_homotopy (D := wholeCategory covers cof a c sortEq) _
    (forgetUnit covers cof a b c complete ab bc) (rightUnit_forget covers cof a b c complete ab bc)).trans
  (Nerve.splitting_homotopy (D := wholeCategory covers cof a c sortEq) _
    (forgetUnit covers cof a b c complete ab bc) (leftUnit_forget covers cof a b c complete ab bc)).symm

end Relative

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves
