import CubicalSignatureAdaptiveRoofNerves

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves

open Signature LedgerIteration ConstructorCharts ScheduledTarget
open RawPrefixRecovery.Models (Rows Full)
open DeclarativeRaw.Named (Names)

universe m

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token Root Label : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  {table : Table SortLabel VarLabel Token Root Label} {header : Table.Checked sorts table}
  {body : Body (J := J) table} {I : Type m} {parts : I → Prefix (C := C) header body}
  (covers : Cover header body parts) (cof : Cofibrations) {A B K D E : Diagram.{m,m,m} J}
  (a : Rows (C := C) header.signature A) (b : Rows (C := C) header.signature B)
  (c : Rows (C := C) header.signature K) (d : Rows (C := C) header.signature D)
  (e : Rows (C := C) header.signature E)

set_option hygiene false in
local notation "Roofs(" first "," last ")" => WholeRoof (sortEq := sortEq) covers cof first last

private noncomputable def reassociate
    (atB : TargetEvaluation.Functional b) (atC : TargetEvaluation.Functional c)
    (ab : Roofs(a,b)) (bc : Roofs(b,c)) (cd : Roofs(c,d)) :
    WholeHom covers cof a d
      (composeRoofs covers atC (composeRoofs covers atB ab bc) cd)
      (composeRoofs covers atB ab (composeRoofs covers atC bc cd)) :=
  Refinement.rebracket covers ab.2 bc.2 cd.2 atB atC

section Pentagon

variable (atB : TargetEvaluation.Functional b) (atC : TargetEvaluation.Functional c) (atD : TargetEvaluation.Functional d)
  (ab : Roofs(a,b)) (bc : Roofs(b,c)) (cd : Roofs(c,d)) (de : Roofs(d,e))

set_option hygiene false in
local notation "AB" => composeRoofs covers atB ab bc
set_option hygiene false in
local notation "BC" => composeRoofs covers atC bc cd
set_option hygiene false in
local notation "CD" => composeRoofs covers atD cd de

/-- The pentagon commutes as an equality of strict refinement maps.
    Both routes return the same four actual rows in the same bracketed
    pullback, including both exterior row triangles. -/
theorem pentagon :
    WholeHom.comp covers
      (reassociate covers cof a c d e atC atD (AB) cd de)
      (reassociate covers cof a b c e atB atC ab bc (CD)) =
    WholeHom.comp covers
      (WholeHom.comp covers
        (composeMoves covers cof a d e atD
          (a := composeRoofs covers atC (AB) cd) (a' := composeRoofs covers atB ab (BC)) (b := de) (b' := de)
          (reassociate covers cof a b c d atB atC ab bc cd) (Refinement.identity covers de.2))
        (reassociate covers cof a b d e atB atD ab (BC) de))
      (composeMoves covers cof a b e atB (a := ab) (a' := ab)
        (b := composeRoofs covers atD (BC) de) (b' := composeRoofs covers atC bc (CD)) (Refinement.identity covers ab.2)
        (reassociate covers cof b c d e atC atD bc cd de)) := by
  apply WholeHom.ext covers
  · exact DiagramMap.ext_components fun _ _ _ =>
      Subtype.ext (Prod.ext rfl (Subtype.ext (Prod.ext rfl (Subtype.ext (Prod.ext rfl rfl)))))
  · intro op row
    rfl

end Pentagon

section Triangle

variable (complete : Full (stage (sortEq := sortEq) covers).written b)
  (ab : Roofs(a,b)) (bc : Roofs(b,c))

set_option hygiene false in
local notation "Func" => complete.1.functional

private noncomputable def unitRoof : Roofs(b,b) :=
  ⟨_, Roof.identity complete cof⟩

set_option hygiene false in
local notation "Unit" => unitRoof covers cof b complete
set_option hygiene false in
local notation "Domain" => composeRoofs covers (Func) ab bc
set_option hygiene false in
local notation "Codomain" => composeRoofs covers (Func) ab (composeRoofs covers (Func) (Unit) bc)

noncomputable def triangleViaRight : WholeHom covers cof a c (Domain) (Codomain) :=
  WholeHom.comp covers
    (composeMoves covers cof a b c (Func) (a := ab) (a' := composeRoofs covers (Func) ab (Unit)) (b := bc) (b' := bc)
      (Refinement.intoRightUnit covers ab.2 complete) (Refinement.identity covers bc.2))
    (reassociate covers cof a b b c (Func) (Func) ab (Unit) bc)

noncomputable def triangleViaLeft : WholeHom covers cof a c (Domain) (Codomain) :=
  composeMoves covers cof a b c (Func) (a := ab) (a' := ab) (b := bc) (b' := composeRoofs covers (Func) (Unit) bc)
    (Refinement.identity covers ab.2) (Refinement.intoLeftUnit covers bc.2 complete)

private theorem row_pair_eq {M N P : Diagram.{m,m,m} J} {f : DiagramMap M P} {g : DiagramMap N P}
    {left : Rows (C := C) header.signature M} {right : Rows (C := C) header.signature N}
    {op : header.signature.Operation}
    {first next : DemandInterpretation.Pullback.Row (f := f) (g := g) (x := left) (y := right) op}
    (a : first.left = next.left) (b : first.right = next.right) : first = next := by
  cases first
  cases next
  cases a
  cases b
  rfl

/-- The unit triangle is exactly the agreement of the two middle
    row witnesses. The underlying carrier triangle always commutes. -/
theorem unit_triangle_iff :
    triangleViaRight covers cof a b c complete ab bc = triangleViaLeft covers cof a b c complete ab bc ↔
      ∀ op (row : (Domain).2.rows.Row op),
        ab.2.right.row (op := op) row.left = bc.2.left.row (op := op) row.right := by
  constructor
  · intro same op row
    exact congrArg (fun arrow : WholeHom covers cof a c (Domain) (Codomain) =>
      (arrow.carries.row (op := op) row).right.left) same
  · intro agrees
    apply WholeHom.ext covers
    · exact DiagramMap.ext_components fun _ _ point =>
        Subtype.ext (Prod.ext rfl (Subtype.ext (Prod.ext point.property.symm rfl)))
    · intro op row
      exact row_pair_eq rfl (row_pair_eq (agrees op row) rfl)

end Triangle

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves
