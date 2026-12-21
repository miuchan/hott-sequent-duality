import SyntacticCwFHammockSixColumnDiagrams
import SyntacticCwFHammockFramedRoofTriangles
import CubicalSignatureHypercoverSpanComposition

namespace SyntacticCwF.Hammock.RightUnitPaddedTriangle

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open OperationalHypercovers (Cocycle HypercoverSystem)
open RoofNerves
open NatCubical.Glue.Sections.SignatureHypercoverSpanComposition (pair compose)
open SixColumnDiagrams (Row Move Marked)

universe u
noncomputable section

variable {C : SortCategory.{u,u}} (V : Marking C) (covers : HypercoverSystem (D := C) V.weak) {A E : C.Obj}
  (f : Cocycle V.weak A E) (idRoof : Cocycle V.weak E E)
  (graph : C.Hom E idRoof.apex)
  (coverRead : C.thenDo graph idRoof.left = C.id E)
  (exitRead : C.thenDo graph idRoof.right = C.id E)
local infixr:70 " ≫ " => C.thenDo

private abbrev Q := pair covers f idRoof

/-- The first roof followed by the literal identity word, padded to
    match the binary sweep on the chosen identity roof. -/
def deleted : Row V A E :=
  ⟨f.apex, E, E, E, E, f.left, f.right, C.id E, C.id E, C.id E, C.id E, f.cover, V.identity E, V.identity E⟩

/-- The original four expanded columns with the selected identity
    roof written separately. The final identity pair is fixed. -/
def expanded : Row V A E :=
  ⟨f.apex, E, idRoof.apex, E, E, f.left, f.right, idRoof.left, idRoof.right, C.id E, C.id E,
    f.cover, idRoof.cover, V.identity E⟩

/-- The strong binary pullback, with the precise idle backward seam
    of the original binary compression. -/
def pulled : Row V A E :=
  ⟨(Q V covers f idRoof).apex, idRoof.apex, idRoof.apex, E, E, (compose covers f idRoof).left,
    (Q V covers f idRoof).right, C.id _, idRoof.right, C.id E, C.id E,
    (compose covers f idRoof).cover, V.identity _, V.identity E⟩

include coverRead in
private theorem fits : C.id f.apex ≫ f.right = (f.right ≫ graph) ≫ idRoof.left :=
  (C.id_then _).trans ((C.assoc _ _ _).trans ((congrArg (C.thenDo f.right) coverRead).trans (C.then_id _))).symm

/-- The direct unit inclusion into the actual pullback composite. -/
def insertApex : C.Hom f.apex (Q V covers f idRoof).apex := (Q V covers f idRoof).lift _ _ (fits V f idRoof graph coverRead)

theorem insert_left : insertApex V covers f idRoof graph coverRead ≫ (Q V covers f idRoof).left = C.id f.apex :=
  (Q V covers f idRoof).lift_left _ _ _
theorem insert_right : insertApex V covers f idRoof graph coverRead ≫ (Q V covers f idRoof).right = f.right ≫ graph :=
  (Q V covers f idRoof).lift_right _ _ _

/-- The local identity insertion sweep's actual step uses the chosen
    graph of the identity and otherwise identity comparisons. -/
def deletionMove : Move (deleted V f) (expanded V f idRoof) :=
  ⟨C.id _, C.id _, graph, C.id _, C.id _, C.id_then _, (C.id_then _).trans (C.then_id _).symm,
    coverRead.trans (C.then_id _).symm, exitRead.trans (C.then_id _).symm,
    rfl, C.id_then _⟩

/-- The binary compression step is the original two-leg pullback
    sweep at the separately chosen identity roof. -/
def binaryMove : Move (pulled V covers f idRoof) (expanded V f idRoof) :=
  ⟨(Q V covers f idRoof).left, idRoof.left, C.id _, C.id _, C.id _, rfl,
    (Q V covers f idRoof).square, (C.id_then _).trans (C.id_then _).symm,
    (C.id_then _).trans (C.then_id _).symm, rfl, C.id_then _⟩

/-- The identity graph yields the direct comparison to the selected
    pullback while both intermediate backward seams remain idle. -/
def unitMove : Move (deleted V f) (pulled V covers f idRoof) :=
  ⟨insertApex V covers f idRoof graph coverRead, graph, graph, C.id _, C.id _,
    (C.assoc _ _ _).symm.trans ((congrArg (· ≫ f.left) (insert_left V covers f idRoof graph coverRead)).trans (C.id_then _)),
    insert_right V covers f idRoof graph coverRead, (C.then_id _).trans (C.id_then _).symm,
    exitRead.trans (C.then_id _).symm, rfl, C.id_then _⟩

/-- The raw identity insertion step and the route through the
    actual strong binary pullback commute before width reduction. -/
theorem commutes : (SixColumnDiagrams.category V A E).thenDo (unitMove V covers f idRoof graph coverRead exitRead)
    (binaryMove V covers f idRoof) = deletionMove V f idRoof graph coverRead exitRead :=
  Move.ext (insert_left V covers f idRoof graph coverRead) coverRead (C.then_id _) (C.id_then _) (C.id_then _)

variable (W : Marking C) (keep : ∀ {X Y} (f : C.Hom X Y), V.weak f → W.weak f)
  (cancel : ∀ {X Y Z} (f : C.Hom X Y) (g : C.Hom Y Z), W.weak g → W.weak (C.thenDo f g) → W.weak f)

include keep cancel coverRead in
private theorem graph_marked : W.weak graph := by
  have composed : W.weak (C.thenDo graph idRoof.left) :=
    Eq.mpr (congrArg (fun f : C.Hom E E => W.weak f) coverRead) (W.identity E)
  exact cancel graph idRoof.left (keep idRoof.left idRoof.cover) composed
include keep cancel in
private theorem insert_marked : W.weak (insertApex V covers f idRoof graph coverRead) := by
  have composed : W.weak (C.thenDo (insertApex V covers f idRoof graph coverRead) (Q V covers f idRoof).left) :=
    Eq.mpr (congrArg (fun g : C.Hom f.apex f.apex => W.weak g) (insert_left V covers f idRoof graph coverRead)) (W.identity f.apex)
  exact cancel (insertApex V covers f idRoof graph coverRead) (Q V covers f idRoof).left
    (keep _ (covers.baseChange f.right idRoof.left idRoof.cover).property) composed

include keep cancel in
private theorem unit_marked : Marked V A E W (unitMove V covers f idRoof graph coverRead exitRead) :=
  ⟨insert_marked V covers f idRoof graph coverRead W keep cancel, graph_marked V idRoof graph coverRead W keep cancel,
    graph_marked V idRoof graph coverRead W keep cancel, W.identity _, W.identity _⟩
include keep in
private theorem binary_marked : Marked V A E W (binaryMove V covers f idRoof) :=
  ⟨keep _ (covers.baseChange f.right idRoof.left idRoof.cover).property, keep _ idRoof.cover,
    W.identity _, W.identity _, W.identity _⟩
include keep cancel in
private theorem deletion_marked : Marked V A E W (deletionMove V f idRoof graph coverRead exitRead) :=
  ⟨W.identity _, W.identity _, graph_marked V idRoof graph coverRead W keep cancel, W.identity _, W.identity _⟩

private abbrev Phases := SixColumnDiagrams.markedCategory V A E W

abbrev first := (⟨unitMove V covers f idRoof graph coverRead exitRead,
  unit_marked V covers f idRoof graph coverRead exitRead W keep cancel⟩ : (Phases V W).Hom (deleted V f) (pulled V covers f idRoof))
abbrev second := (⟨binaryMove V covers f idRoof, binary_marked V covers f idRoof W keep⟩ :
  (Phases V W).Hom (pulled V covers f idRoof) (expanded V f idRoof))
abbrev diagonal := (⟨deletionMove V f idRoof graph coverRead exitRead,
  deletion_marked V f idRoof graph coverRead exitRead W keep cancel⟩ :
  (Phases V W).Hom (deleted V f) (expanded V f idRoof))

/-- A concrete two-simplex of original padded strong words joining
    the local identity deletion step to binary pullback compression.
    Phase moves only have the ambient marking. -/
def fill : Nerve.Simplex (Phases V W (A := A) (E := E)) 2 :=
  FramedRoofTriangles.triangle (first V covers f idRoof graph coverRead exitRead W keep cancel) (second V covers f idRoof W keep)

/-- The diagonal of the padded two-simplex is the exact identity
    insertion/deletion step, retaining all original squares. -/
theorem diagonal_face :
    Nerve.restrict (fill V covers f idRoof graph coverRead exitRead W keep cancel)
      (NatCubical.Glue.Sections.SignatureSimplicialHorn.omitVertex (1 : Fin 3)) =
    FramedRoofTriangles.side (diagonal V f idRoof graph coverRead exitRead W keep cancel) :=
  (FramedRoofTriangles.triangle_diagonal _ _).trans (congrArg FramedRoofTriangles.side
    (Subtype.ext (commutes V covers f idRoof graph coverRead exitRead)))

end
end SyntacticCwF.Hammock.RightUnitPaddedTriangle
