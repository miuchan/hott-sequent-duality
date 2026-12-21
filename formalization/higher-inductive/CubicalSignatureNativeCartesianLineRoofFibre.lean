import CubicalSignatureNativeVaryingCartesianRoofLegs

namespace NatCubical.Glue.Sections.SignatureNativeCartesianLineRoofFibre

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCylinders (cylinder)
open SignatureNativePrefixCodeLineModels (Endpoint Model Arrow)
open SignatureNativeCodeLineFixedFibre (fixedEnds install read fibreCategory)
open SignatureNativeFixedCodeLineTransport (Line)
open SignatureNativeMixedCodeLineExtension (Marked)
open SignatureNativeVaryingCartesianLine (object projection projection_marked factor factor_commutes factor_unique)
open SignatureNativeVaryingCartesianRoofLegs (vertical_marked)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open OperationalHypercovers (Cocycle)
open RoofLocalization (Functor)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {S : Shape P.paths} {ends : Bool → Endpoint S}
  {W : P.models.Obj} {X Y : Model ends}
  (left : P.models.Hom W X.old) (right : P.models.Hom W Y.old) (mark : P.Marked left)
  (leftEnds : ∀ side, ((ends side).change left).Lift) (rightEnds : ∀ side, ((ends side).change right).Lift)

private abbrev models := SignatureNativePrefixCodeLineModels.category ends

private abbrev put := install ends W

private abbrev vertical := fibreCategory ends W

private abbrev leftModel := read ends (object X left leftEnds)
private abbrev rightModel := read ends (object Y right rightEnds)

/-- Roofs in the actual varying line category over the two prescribed
    earlier roof legs, retaining the fixed earlier model of the apex. -/
structure Roof where
  apex : Line (fixedEnds ends W)
  incoming : Arrow (put apex) X
  outgoing : Arrow (put apex) Y
  incoming_old : incoming.native.old = left
  outgoing_old : outgoing.native.old = right
  incoming_mark : Marked P ends incoming

variable {left right}

structure Move (first next : Roof left right) where
  value : (vertical (ends := ends) (W := W)).Hom first.apex next.apex
  left : value.val.thenMap next.incoming = first.incoming
  right : value.val.thenMap next.outgoing = first.outgoing

private theorem Move.ext {first next : Roof left right} {one later : Move first next}
    (same : one.value = later.value) : one = later := by
  cases one
  cases later
  cases same
  rfl

/-- Refinements retain both actual roof triangles and the identity of
    the specified earlier apex. -/
def category : PrincipalMatching.SortCategory.{u+1,u+1} where
  Obj := Roof left right
  Hom := Move
  id roof := ⟨(vertical (ends := ends) (W := W)).id roof.apex,
    (models (ends := ends)).id_then _, (models (ends := ends)).id_then _⟩
  thenDo first next := ⟨(vertical (ends := ends) (W := W)).thenDo first.value next.value,
    ((models (ends := ends)).assoc _ _ _).trans
      ((congrArg first.value.val.thenMap next.left).trans first.left),
    ((models (ends := ends)).assoc _ _ _).trans
      ((congrArg first.value.val.thenMap next.right).trans first.right)⟩
  id_then f := Move.ext ((vertical (ends := ends) (W := W)).id_then f.value)
  then_id f := Move.ext ((vertical (ends := ends) (W := W)).then_id f.value)
  assoc f g h := Move.ext ((vertical (ends := ends) (W := W)).assoc f.value g.value h.value)

variable (left right)

private abbrev verticalMark {A D : (vertical (ends := ends) (W := W)).Obj}
    (f : (vertical (ends := ends) (W := W)).Hom A D) := Marked P ends f.val

abbrev fixedRoofs :=
  Cocycle.category (D := vertical (ends := ends) (W := W)) verticalMark (leftModel left leftEnds) (rightModel right rightEnds)

private def fixed (roof : Roof left right) : (fixedRoofs left right leftEnds rightEnds).Obj where
  apex := roof.apex
  left := ⟨factor X left leftEnds roof.incoming (P.models.id W)
    (roof.incoming_old.trans (P.models.id_then left).symm), rfl⟩
  right := ⟨factor Y right rightEnds roof.outgoing (P.models.id W)
    (roof.outgoing_old.trans (P.models.id_then right).symm), rfl⟩
  cover := vertical_marked X roof.incoming left leftEnds roof.incoming_old roof.incoming_mark

private theorem fixed_left (roof : Roof left right) :
    ((fixed left right leftEnds rightEnds roof).left.val).thenMap (projection X left leftEnds) = roof.incoming :=
  factor_commutes X left leftEnds _ _ _

private theorem fixed_right (roof : Roof left right) :
    ((fixed left right leftEnds rightEnds roof).right.val).thenMap (projection Y right rightEnds) = roof.outgoing :=
  factor_commutes Y right rightEnds _ _ _

/-- Factoring both original legs acts on the entire strict fibre over
    the prescribed earlier roof. The apex and every vertical refinement
    are preserved exactly. -/
def factorRoofs : Functor (category (left := left) (right := right)) (fixedRoofs left right leftEnds rightEnds) where
  obj := fixed left right leftEnds rightEnds
  map {A D} move := {
    value := move.value
    left := Subtype.ext (factor_unique X left leftEnds A.incoming (P.models.id W)
      (A.incoming_old.trans (P.models.id_then left).symm) _
      ((congrArg (fun prior => P.models.thenDo prior (P.models.id W)) move.value.property).trans (P.models.id_then _))
      (((models (ends := ends)).assoc _ _ _).trans
        ((congrArg move.value.val.thenMap (fixed_left left right leftEnds rightEnds D)).trans move.left)))
    right := Subtype.ext (factor_unique Y right rightEnds A.outgoing (P.models.id W)
      (A.outgoing_old.trans (P.models.id_then right).symm) _
      ((congrArg (fun prior => P.models.thenDo prior (P.models.id W)) move.value.property).trans (P.models.id_then _))
      (((models (ends := ends)).assoc _ _ _).trans
        ((congrArg move.value.val.thenMap (fixed_right left right leftEnds rightEnds D)).trans move.right))) }
  map_id _ := Cocycle.Refinement.ext verticalMark rfl
  map_comp _ _ := Cocycle.Refinement.ext verticalMark rfl

private def original (roof : (fixedRoofs left right leftEnds rightEnds).Obj) : Roof left right where
  apex := roof.apex
  incoming := roof.left.val.thenMap (projection X left leftEnds)
  outgoing := roof.right.val.thenMap (projection Y right rightEnds)
  incoming_old := (congrArg (fun f => P.models.thenDo f left) roof.left.property).trans (P.models.id_then left)
  outgoing_old := (congrArg (fun f => P.models.thenDo f right) roof.right.property).trans (P.models.id_then right)
  incoming_mark := (P.adjoinUniverse (cylinder S)).composeMarked roof.cover (projection_marked X left leftEnds mark)

/-- Reattach the two genuine Cartesian projection arrows to each
    fixed-fibre roof, with its original marked incoming leg. -/
def glueRoofs : Functor (fixedRoofs left right leftEnds rightEnds) (category (left := left) (right := right)) where
  obj := original left right mark leftEnds rightEnds
  map move := {
    value := move.value
    left := ((models (ends := ends)).assoc _ _ _).symm.trans
      (congrArg (fun f => f.val.thenMap (projection X left leftEnds)) move.left)
    right := ((models (ends := ends)).assoc _ _ _).symm.trans
      (congrArg (fun f => f.val.thenMap (projection Y right rightEnds)) move.right) }
  map_id _ := Move.ext rfl
  map_comp _ _ := Move.ext rfl

private theorem roof_ext {A D : Roof left right} (apex : A.apex = D.apex)
    (first : HEq A.incoming D.incoming) (next : HEq A.outgoing D.outgoing) : A = D := by
  cases A
  cases D
  cases apex
  cases first
  cases next
  rfl

private theorem fixed_ext {A D : (fixedRoofs left right leftEnds rightEnds).Obj} (apex : A.apex = D.apex)
    (first : HEq A.left D.left) (next : HEq A.right D.right) : A = D := by
  cases A
  cases D
  cases apex
  cases first
  cases next
  rfl

private theorem original_fixed (roof : Roof left right) :
    original left right mark leftEnds rightEnds (fixed left right leftEnds rightEnds roof) = roof :=
  roof_ext left right rfl (heq_of_eq (fixed_left left right leftEnds rightEnds roof))
    (heq_of_eq (fixed_right left right leftEnds rightEnds roof))

private theorem fixed_original (roof : (fixedRoofs left right leftEnds rightEnds).Obj) :
    fixed left right leftEnds rightEnds (original left right mark leftEnds rightEnds roof) = roof := by
  let first := fixed left right leftEnds rightEnds (original left right mark leftEnds rightEnds roof)
  have leftEq : first.left = roof.left :=
    Subtype.ext ((factor_unique X left leftEnds (roof.left.val.thenMap (projection X left leftEnds))
      (P.models.id W) (((congrArg (fun a => P.models.thenDo a left) roof.left.property).trans
        (P.models.id_then left)).trans (P.models.id_then left).symm) roof.left.val roof.left.property rfl).symm)
  have rightEq : first.right = roof.right :=
    Subtype.ext ((factor_unique Y right rightEnds (roof.right.val.thenMap (projection Y right rightEnds))
      (P.models.id W) (((congrArg (fun a => P.models.thenDo a right) roof.right.property).trans
        (P.models.id_then right)).trans (P.models.id_then right).symm) roof.right.val roof.right.property rfl).symm)
  exact fixed_ext left right leftEnds rightEnds rfl (heq_of_eq leftEq) (heq_of_eq rightEq)

private theorem Move.heq_ext {A D A' D' : Roof left right} {first : Move A D} {next : Move A' D'}
    (sameA : A = A') (sameD : D = D') (same : HEq first.value next.value) : HEq first next := by
  cases sameA
  cases sameD
  exact heq_of_eq (Move.ext (eq_of_heq same))

private theorem fixed_heq {A D A' D' : (fixedRoofs left right leftEnds rightEnds).Obj}
    {first : (fixedRoofs left right leftEnds rightEnds).Hom A D}
    {next : (fixedRoofs left right leftEnds rightEnds).Hom A' D'}
    (sameA : A = A') (sameD : D = D') (same : HEq first.value next.value) : HEq first next := by
  cases sameA
  cases sameD
  exact heq_of_eq (Cocycle.Refinement.ext verticalMark (eq_of_heq same))

/-- Both descriptions retain every strict refinement, including all
    strings of composable refinements in the original nerve. -/
theorem factor_glue :
    (factorRoofs left right leftEnds rightEnds).comp (glueRoofs left right mark leftEnds rightEnds) =
      RoofNerves.Nerve.identity _ :=
  Functor.ext_pointwise (original_fixed left right mark leftEnds rightEnds) fun {_ _} _ =>
    Move.heq_ext left right (original_fixed left right mark leftEnds rightEnds _)
      (original_fixed left right mark leftEnds rightEnds _) HEq.rfl

theorem glue_factor :
    (glueRoofs left right mark leftEnds rightEnds).comp (factorRoofs left right leftEnds rightEnds) =
      RoofNerves.Nerve.identity _ :=
  Functor.ext_pointwise (fixed_original left right mark leftEnds rightEnds) fun {_ _} _ =>
    fixed_heq left right leftEnds rightEnds (fixed_original left right mark leftEnds rightEnds _)
      (fixed_original left right mark leftEnds rightEnds _) HEq.rfl

end
end NatCubical.Glue.Sections.SignatureNativeCartesianLineRoofFibre
